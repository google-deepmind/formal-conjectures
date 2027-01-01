#!/usr/bin/env python3
"""Tests for Verso fragment extraction."""

import contextlib
import io
import json
import os
import sys
import tempfile
import unittest
from unittest import mock

import extract_verso_fragments as extract


def _write_page(base_dir, rel_path, content):
    path = os.path.join(base_dir, rel_path)
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w', encoding='utf-8') as f:
        f.write(content)
    return path


class ExtractFromHtmlTest(unittest.TestCase):

    def test_module_metadata_root_search_and_title_entities(self):
        with tempfile.TemporaryDirectory() as directory:
            nested = _write_page(
                directory,
                os.path.join('FormalConjectures', 'ErdosProblems', '1', 'index.html'),
                '<title>  FormalConjectures.ErdosProblems.«1»  </title>',
            )
            root = _write_page(
                directory,
                'index.html',
                '<title>Redirecting to the module index</title>',
            )
            search = _write_page(
                directory,
                os.path.join('search', 'index.html'),
                '<title>Search</title>',
            )
            entities = _write_page(
                directory,
                os.path.join('Mod', 'index.html'),
                '<title>Foo&#46;Bar</title><title>Other.Mod</title>',
            )
            empty_first = _write_page(
                directory,
                os.path.join('Empty', 'index.html'),
                '<title></title><title>Later.Mod</title>',
            )

            self.assertEqual(
                extract.extract_from_html(nested, directory),
                ('/FormalConjectures/ErdosProblems/1/', 'FormalConjectures.ErdosProblems.«1»', None, {}),
            )
            self.assertEqual(extract.extract_from_html(root, directory)[:2], ('/', None))
            self.assertEqual(extract.extract_from_html(search, directory)[:2], ('/search/', None))
            self.assertEqual(extract.extract_from_html(entities, directory)[1], 'Foo.Bar')
            self.assertIsNone(extract.extract_from_html(empty_first, directory)[1])

    def test_mod_doc_combined_nested_and_empty_first(self):
        with tempfile.TemporaryDirectory() as directory:
            combined = _write_page(
                directory,
                os.path.join('Combined', 'index.html'),
                '<div class="md-text mod-doc"><p>Module &amp; theorem doc</p></div>'
                '<code class="hl lean block"><span class="token const" '
                'data-binding="const-Foo.x" id="x1">x</span></code>',
            )
            nested = _write_page(
                directory,
                os.path.join('Nested', 'index.html'),
                '<div class="mod-doc">outer <div class="mod-doc">inner</div> tail</div>',
            )
            empty_first = _write_page(
                directory,
                os.path.join('Empty', 'index.html'),
                '<div class="mod-doc">   </div><div class="mod-doc"><p>Second</p></div>',
            )

            _, _, mod_doc, const_map = extract.extract_from_html(combined, directory)
            self.assertEqual(mod_doc, '<p>Module &amp; theorem doc</p>')
            self.assertEqual(
                const_map,
                {'Foo.x': {'url': '/Combined/#x1', 'anchor': 'x1', 'docHtml': '<p>Module &amp; theorem doc</p>'}},
            )
            self.assertEqual(
                extract.extract_from_html(nested, directory)[2],
                'outer <div class="mod-doc">inner</div> tail',
            )
            self.assertEqual(extract.extract_from_html(empty_first, directory)[2], '')

    def test_bindings_share_doc_skip_usage_and_keep_last_duplicate(self):
        with tempfile.TemporaryDirectory() as directory:
            page = _write_page(
                directory,
                os.path.join('Mod', 'index.html'),
                '<div class="md-text"><p>Shared doc</p></div>'
                '<span data-binding="const-Outside" id="o1">o</span>'
                '<code class="hl lean block">'
                '<span data-binding="const-Foo.a" id="a1">a</span> '
                '<span data-binding="const-Foo.used">u</span> '
                '<span data-binding="const-A&amp;B" id="a&quot;1">ab</span> '
                '<span data-binding="other-Skip" id="s1">skip</span> '
                '<span data-binding="const-Dup" id="d1">d</span>'
                '</code>'
                '<code class="hl lean"><span data-binding="const-Dup" id="d2">d</span></code>',
            )
            _, _, _, const_map = extract.extract_from_html(page, directory)
            self.assertEqual(
                const_map,
                {
                    'Outside': {'url': '/Mod/#o1', 'anchor': 'o1'},
                    'Foo.a': {'url': '/Mod/#a1', 'anchor': 'a1', 'docHtml': '<p>Shared doc</p>'},
                    'A&B': {'url': '/Mod/#a"1', 'anchor': 'a"1', 'docHtml': '<p>Shared doc</p>'},
                    'Dup': {'url': '/Mod/#d2', 'anchor': 'd2'},
                },
            )

    def test_docstring_immediacy_and_scoping(self):
        with tempfile.TemporaryDirectory() as directory:
            page = _write_page(
                directory,
                os.path.join('Mod', 'index.html'),
                '<section>'
                '<div class="md-text"><p>Doc 1</p></div>'
                '<code class="hl lean"><span data-binding="const-Used">u</span></code>'
                '<code class="hl lean"><span data-binding="const-First" id="f1">f</span></code>'
                '<code class="hl lean"><span data-binding="const-Second" id="s1">s</span></code>'
                '<div class="md-text"><p>Doc 2</p></div>'
                '<code class="hl"><code class="hl">'
                '<span data-binding="const-Inner" id="i1">i</span></code></code>'
                '<code class="hl"><span data-binding="const-AfterNested" id="an1">a</span></code>'
                '<div class="md-text"><p>Old</p></div>'
                '<div class="md-text">   </div>'
                '<code class="hl"><span data-binding="const-AfterEmpty" id="ae1">e</span></code>'
                '<div class="md-text"><p>Parent</p></div>'
                '<div><code class="hl"><span data-binding="const-Wrapped" id="w1">w</span></code></div>'
                '</section>',
            )
            _, _, _, const_map = extract.extract_from_html(page, directory)
            self.assertEqual(const_map['First']['docHtml'], '<p>Doc 1</p>')
            for name in ('Second', 'Inner', 'AfterNested', 'AfterEmpty', 'Wrapped'):
                self.assertNotIn('docHtml', const_map[name])

    def test_comments_raw_tags_self_closing_and_quoted_attrs(self):
        with tempfile.TemporaryDirectory() as directory:
            page = _write_page(
                directory,
                os.path.join('Mod', 'index.html'),
                '<!-- <title>Fake.Comment</title><div class="mod-doc">bad</div> -->'
                '<script>const s = "<div class=\\"mod-doc\\">bad</div>'
                '<span data-binding=\\"const-Fake\\" id=\\"x\\"></span>";</script>'
                '<style>.x::before { content: "<div class=\\"mod-doc\\">bad</div>"; }</style>'
                '<textarea><div class="mod-doc">bad</div></textarea>'
                '<title>Real.Mod</title>'
                '<DIV data-x="a>b" CLASS=\'md-text\nmod-doc\'>'
                'line1<br><img src="x.png" alt="a>b"></DIV>'
                '<CODE class=hl><SPAN DATA-BINDING="const-Real" ID=r1>r</SPAN></CODE>',
            )
            _, name, doc, const_map = extract.extract_from_html(page, directory)
            expected = 'line1<br><img src="x.png" alt="a>b">'
            self.assertEqual(name, 'Real.Mod')
            self.assertEqual(doc, expected)
            self.assertEqual(const_map, {'Real': {'url': '/Mod/#r1', 'anchor': 'r1', 'docHtml': expected}})

            self_closing = _write_page(
                directory,
                os.path.join('SelfClose', 'index.html'),
                '<title/><title>Ignored.Mod</title><script src="x.js"/>'
                '<div class="mod-doc"><p>Kept</p></div>'
                '<code class="hl"><span data-binding="const-Ok" id="ok1">ok</span></code>',
            )
            _, sc_name, sc_doc, sc_map = extract.extract_from_html(self_closing, directory)
            self.assertIsNone(sc_name)
            self.assertEqual(sc_doc, '<p>Kept</p>')
            self.assertEqual(list(sc_map.keys()), ['Ok'])


class MainCliTest(unittest.TestCase):

    def test_missing_input_dir_supports_bare_and_nested_output_paths(self):
        with tempfile.TemporaryDirectory() as directory, contextlib.chdir(directory):
            for out_path in ('empty.json', os.path.join('nested', 'empty.json')):
                stderr = io.StringIO()
                with (
                    mock.patch.object(sys, 'argv', ['extract_verso_fragments.py', 'missing', out_path]),
                    contextlib.redirect_stderr(stderr),
                ):
                    extract.main()
                with open(out_path, encoding='utf-8') as f:
                    self.assertEqual(json.load(f), {'modules': [], 'moduleDocs': {}, 'constLinks': {}})

    def test_extracts_sorted_modules_utf8_and_bare_output_filename(self):
        with tempfile.TemporaryDirectory() as directory, contextlib.chdir(directory):
            html_dir = os.path.join(directory, 'html')
            _write_page(html_dir, 'index.html', '<title>Redirecting to the module index</title>')
            _write_page(html_dir, os.path.join('search', 'index.html'), '<title>Search</title>')
            _write_page(
                html_dir,
                os.path.join('Z', 'index.html'),
                '<title>Zeta.«1»</title>'
                '<div class="mod-doc"><p>α + β</p></div>'
                '<div class="md-text"><p>Doc ∑</p></div>'
                '<code class="hl"><span data-binding="const-Zeta.f" id="zf">f</span></code>',
            )
            _write_page(
                html_dir,
                os.path.join('A', 'index.html'),
                '<title>Alpha</title><div class="mod-doc">   </div>'
                '<code class="hl"><span data-binding="const-Alpha.g" id="ag">g</span></code>',
            )

            stdout = io.StringIO()
            with (
                mock.patch.object(sys, 'argv', ['extract_verso_fragments.py', html_dir, 'out.json']),
                contextlib.redirect_stdout(stdout),
            ):
                extract.main()
            with open('out.json', encoding='utf-8') as f:
                data = json.load(f)

            self.assertEqual(data['modules'], [{'name': 'Alpha', 'url': '/A/'}, {'name': 'Zeta.«1»', 'url': '/Z/'}])
            self.assertEqual(data['moduleDocs'], {'/Z/': '<p>α + β</p>'})
            self.assertEqual(
                data['constLinks'],
                {
                    'Alpha.g': {'url': '/A/#ag', 'anchor': 'ag'},
                    'Zeta.f': {'url': '/Z/#zf', 'anchor': 'zf', 'docHtml': '<p>Doc ∑</p>'},
                },
            )


if __name__ == '__main__':
    unittest.main()
