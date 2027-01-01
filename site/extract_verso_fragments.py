#!/usr/bin/env python3
"""
Extract Verso fragments from literate HTML output.

Produces a compact JSON with:
- modules: [{ name, url }] for every rendered module page, across all libraries
- moduleDocs: module path -> rendered module docstring HTML
- constLinks: Lean const name -> { url, anchor, docHtml }

Usage: python3 extract_verso_fragments.py <literate-html-dir> <output-json>
"""

from dataclasses import dataclass
import html
import json
import os
import re
import sys

# A module page's <title> is the bare module name, e.g.
# `FormalConjectures.ErdosProblems.«1»`. Anything else (the search page, the
# redirect at the root) is not a module.
MODULE_NAME_RE = re.compile(r'^[A-Za-z_][\w«»\'.]*$')

_ATTRS = r'(?:[^>"\']++|"[^"]*+"|\'[^\']*+\')*+'
# Factor the leading '<' so C-level search skips plain text between tags, and
# use possessive quantifiers so malformed tags cannot trigger backtracking.
_TOKEN_RE = re.compile(
    r'<(?:'
    r'!--(?:[^-]++|-(?!->))*+(?:-->|$)'
    r'|(?P<raw>script|style|textarea)(?=[\s/>])' + _ATTRS + r'(?<!/)>.*?(?:</(?P=raw)\s*+>|$)'
    r'|title(?=[\s/>])' + _ATTRS + r'(?<!/)>(?P<title>.*?)(?:</title\s*+>|$)'
    r'|/(?P<close>[A-Za-z][A-Za-z0-9:-]*+)\s*+>'
    r'|(?P<open>[A-Za-z][A-Za-z0-9:-]*+)(?=[\s/>])(?P<attrs>' + _ATTRS + r')>'
    r')',
    re.IGNORECASE | re.DOTALL,
)
_ATTR_RE = re.compile(
    r'([A-Za-z_:][A-Za-z0-9_.:-]*)'
    r'(?:\s*=\s*(?:"([^"]*)"|\'([^\']*)\'|([^\s"\'=<>`]+)))?'
)
_VOID_TAGS = frozenset({
    'area', 'base', 'br', 'col', 'embed', 'hr', 'img',
    'input', 'link', 'meta', 'param', 'source', 'track', 'wbr',
})
_RAW_OR_TITLE_TAGS = frozenset({'title', 'script', 'style', 'textarea'})


@dataclass(slots=True)
class _Frame:
    tag: str
    inner_start: int
    last_md: str | None = None
    is_mod_doc: bool = False
    is_md_text: bool = False
    is_code_hl: bool = False
    has_def: bool = False
    inherited_md: str | None = None


def _write_json(output_json, data):
    """Write JSON data as UTF-8, creating parent directories when specified."""
    output_dir = os.path.dirname(output_json)
    if output_dir:
        os.makedirs(output_dir, exist_ok=True)
    with open(output_json, 'w', encoding='utf-8') as f:
        json.dump(data, f)


def _parse_attrs(attrs):
    """Extract first-seen class, data-binding, and id attribute values."""
    values = {'class': None, 'data-binding': None, 'id': None}
    for match in _ATTR_RE.finditer(attrs):
        name = match.group(1).lower()
        if name not in values or values[name] is not None:
            continue
        raw = next((g for g in match.groups()[1:] if g is not None), '')
        values[name] = html.unescape(raw)
    return values['class'], values['data-binding'], values['id']


def _close_frame(frame, stack, code_stack, content, end_pos, module_doc):
    """Finalize one popped element frame and update its parent's docstring state."""
    if frame.is_mod_doc or frame.is_md_text:
        inner_html = content[frame.inner_start:end_pos].strip()
        if frame.is_mod_doc:
            module_doc = inner_html
        if frame.is_md_text:
            stack[-1].last_md = inner_html
    if frame.is_code_hl:
        code_stack.pop()
        if frame.has_def:
            stack[-1].last_md = None
            if code_stack:
                code_stack[-1].has_def = True
    return module_doc


def _close_matching(tag, tag_start, stack, code_stack, content, module_doc):
    """Pop stack frames up to the nearest open tag matching `tag`."""
    for idx in range(len(stack) - 1, 0, -1):
        if stack[idx].tag == tag:
            while len(stack) > idx:
                module_doc = _close_frame(
                    stack.pop(), stack, code_stack, content, tag_start, module_doc
                )
            break
    return module_doc


def walk_html_files(root):
    """Find all index.html files under root."""
    for dirpath, _, filenames in os.walk(root):
        for f in filenames:
            if f == 'index.html':
                yield os.path.join(dirpath, f)


def extract_from_html(html_path, base_dir):
    """Extract module doc and const links from a Verso HTML file."""
    with open(html_path, encoding='utf-8') as f:
        content = f.read()

    rel = os.path.relpath(os.path.dirname(html_path), base_dir)
    module_path = '/' if rel == '.' else '/' + rel.replace(os.sep, '/') + '/'

    title = ''
    title_seen = False
    module_doc = None
    mod_doc_seen = False
    const_map = {}

    # Sentinel root frame so top-level elements always have a parent frame.
    stack = [_Frame('#doc', 0)]
    code_stack = []

    for match in _TOKEN_RE.finditer(content):
        title_text = match.group('title')
        if title_text is not None:
            if not title_seen:
                title_seen = True
                title = html.unescape(title_text).strip()
            continue

        close_tag = match.group('close')
        if close_tag is not None:
            module_doc = _close_matching(
                close_tag.lower(), match.start(), stack, code_stack, content, module_doc
            )
            continue

        open_tag = match.group('open')
        if open_tag is None:
            continue

        tag = open_tag.lower()
        attrs = match.group('attrs')
        cls = binding = elem_id = None
        if attrs and (tag in ('div', 'code') or 'data-binding' in attrs.lower()):
            cls, binding, elem_id = _parse_attrs(attrs)

        # Check defining-site bindings before pushing so an element never
        # treats itself as its own enclosing <code class="hl">.
        if binding and binding.startswith('const-') and elem_id is not None:
            entry = {'url': module_path + '#' + elem_id, 'anchor': elem_id}
            if code_stack:
                code_frame = code_stack[-1]
                code_frame.has_def = True
                if code_frame.inherited_md:
                    entry['docHtml'] = code_frame.inherited_md
            const_map[binding.removeprefix('const-')] = entry

        if tag in _VOID_TAGS:
            continue
        if tag in _RAW_OR_TITLE_TAGS and attrs.rstrip().endswith('/'):
            if tag == 'title':
                title_seen = True
            continue

        classes = cls.split() if cls and tag in ('div', 'code') else ()
        is_mod_doc = tag == 'div' and 'mod-doc' in classes and not mod_doc_seen
        if is_mod_doc:
            # Mark seen at open time so nested div.mod-doc keeps the outer one.
            mod_doc_seen = True
        is_code_hl = tag == 'code' and 'hl' in classes
        frame = _Frame(
            tag=tag,
            inner_start=match.end(),
            is_mod_doc=is_mod_doc,
            is_md_text=tag == 'div' and 'md-text' in classes,
            is_code_hl=is_code_hl,
            inherited_md=stack[-1].last_md if is_code_hl else None,
        )
        stack.append(frame)
        if is_code_hl:
            code_stack.append(frame)

    end_pos = len(content)
    while len(stack) > 1:
        module_doc = _close_frame(
            stack.pop(), stack, code_stack, content, end_pos, module_doc
        )

    # 0. Module name, from the page title. The search results page is the one
    #    non-module page with a title that looks like a module name.
    module_name = title if MODULE_NAME_RE.match(title) and rel != 'search' else None

    return module_path, module_name, module_doc, const_map


def main():
    if len(sys.argv) < 3:
        print('Usage: python3 extract_verso_fragments.py <literate-html-dir> <output-json>',
              file=sys.stderr)
        sys.exit(1)

    input_dir, output_json = sys.argv[1], sys.argv[2]

    if not os.path.isdir(input_dir):
        print(f'  Warning: {input_dir} not found, writing empty fragments.', file=sys.stderr)
        _write_json(output_json, {'modules': [], 'moduleDocs': {}, 'constLinks': {}})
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
    _write_json(output_json, output)

    file_size = os.path.getsize(output_json)
    with_doc = sum(1 for v in const_links.values() if v.get('docHtml'))
    print(f'  Extracted {len(modules)} module pages, {len(module_docs)} module docstrings, '
          f'{len(const_links)} constants ({with_doc} with docstrings).')
    print(f'  Output: {file_size / 1024:.0f} KB')


if __name__ == '__main__':
    main()
