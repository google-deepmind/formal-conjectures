#!/usr/bin/env python3
"""
Extract Verso fragments from literate HTML output.

Produces a compact JSON with:
- modules: [{ name, url }] for every rendered module page, across all libraries
- moduleDocs: module path -> rendered module docstring HTML
- constLinks: Lean const name -> { url, anchor, docHtml }

Usage: python3 extract_verso_fragments.py <literate-html-dir> <output-json>
"""

import errno
import json
import os
import re
import sys

try:
    from bs4 import BeautifulSoup
except ImportError:
    BeautifulSoup = None

# A module page's <title> is the bare module name, e.g.
# `FormalConjectures.ErdosProblems.«1»`. Anything else (the search page, the
# redirect at the root) is not a module.
MODULE_NAME_RE = re.compile(r'^[A-Za-z_][\w«»\'.]*$')


def write_json(output_json, payload):
    """Write JSON payload to output_json, creating parent directories if present."""
    if (
        output_json.endswith(os.sep)
        or (os.altsep and output_json.endswith(os.altsep))
        or os.path.isdir(output_json)
    ):
        raise IsADirectoryError(errno.EISDIR, os.strerror(errno.EISDIR), output_json)
    parent = os.path.dirname(output_json)
    if parent:
        os.makedirs(parent, exist_ok=True)
    with open(output_json, 'w', encoding='utf-8') as f:
        json.dump(payload, f)


def walk_html_files(root):
    """Find all index.html files under root."""
    for dirpath, _, filenames in os.walk(root):
        for f in filenames:
            if f == 'index.html':
                yield os.path.join(dirpath, f)


def extract_from_html(html_path, base_dir):
    """Extract module doc and const links from a Verso HTML file."""
    if BeautifulSoup is None:
        raise ImportError('beautifulsoup4 is required to parse Verso HTML files')
    with open(html_path, encoding='utf-8') as f:
        soup = BeautifulSoup(f, 'lxml')

    rel = os.path.relpath(os.path.dirname(html_path), base_dir)
    module_path = '/' + rel.replace(os.sep, '/') + '/'

    # 0. Module name, from the page title. The search results page is the one
    #    non-module page with a title that looks like a module name.
    title_el = soup.find('title')
    title = title_el.get_text(strip=True) if title_el else ''
    module_name = title if MODULE_NAME_RE.match(title) and rel != 'search' else None

    # 1. Module docstring: <div class="mod-doc">...</div>
    mod_doc_el = soup.find('div', class_='mod-doc')
    module_doc = mod_doc_el.decode_contents().strip() if mod_doc_el else None

    # 2. Find ALL const bindings that have an id (defining sites only).
    #    Usage-site references (like Nat.primeFactors inside a proof)
    #    have data-binding but no id.
    const_map = {}
    bindings = soup.find_all(
        attrs={
            'data-binding': lambda v: v and v.startswith('const-'),
            'id': True,
        }
    )

    for binding in bindings:
        lean_name = binding['data-binding'].removeprefix('const-')
        verso_id = binding['id']

        # Find the enclosing <code class="hl lean"> block
        code_block = binding.find_parent('code', class_='hl')
        doc_html = None

        if code_block:
            # Walk backward from the code block to find the nearest
            # <div class="md-text"> sibling (the docstring).
            prev_md = code_block.find_previous_sibling('div', class_='md-text')

            if prev_md:
                # Ensure this docstring belongs to *this* definition,
                # not an earlier one. Check for any intervening code block
                # that contains a defining-site binding.
                is_immediate = True
                for sibling in prev_md.find_next_siblings('code', class_='hl'):
                    if sibling == code_block:
                        break
                    if sibling.find(
                        attrs={
                            'data-binding': lambda v: v and v.startswith('const-'),
                            'id': True,
                        }
                    ):
                        is_immediate = False
                        break

                if is_immediate:
                    doc_html = prev_md.decode_contents().strip()

        entry = {
            'url': module_path + '#' + verso_id,
            'anchor': verso_id,
        }
        if doc_html:
            entry['docHtml'] = doc_html
        const_map[lean_name] = entry

    return module_path, module_name, module_doc, const_map


def main():
    if len(sys.argv) < 3:
        print('Usage: python3 extract_verso_fragments.py <literate-html-dir> <output-json>',
              file=sys.stderr)
        sys.exit(1)

    input_dir, output_json = sys.argv[1], sys.argv[2]

    if not os.path.isdir(input_dir):
        print(f'  Warning: {input_dir} not found, writing empty fragments.', file=sys.stderr)
        write_json(output_json, {'modules': [], 'moduleDocs': {}, 'constLinks': {}})
        return

    html_files = list(walk_html_files(input_dir))
    print(f'  Scanning {len(html_files)} Verso HTML files...')

    modules = []
    module_docs = {}
    const_links = {}

    for html_file in html_files:
        module_path, module_name, module_doc, const_map = extract_from_html(html_file, input_dir)
        if module_name:
            modules.append({'name': module_name, 'url': module_path})
        if module_doc:
            module_docs[module_path] = module_doc
        const_links.update(const_map)

    modules.sort(key=lambda m: m['name'])

    output = {
        'modules': modules,
        'moduleDocs': module_docs,
        'constLinks': const_links,
    }
    write_json(output_json, output)

    file_size = os.path.getsize(output_json)
    with_doc = sum(1 for v in const_links.values() if v.get('docHtml'))
    print(f'  Extracted {len(modules)} module pages, {len(module_docs)} module docstrings, '
          f'{len(const_links)} constants ({with_doc} with docstrings).')
    print(f'  Output: {file_size / 1024:.0f} KB')


if __name__ == '__main__':
    main()
