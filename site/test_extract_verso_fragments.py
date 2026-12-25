#!/usr/bin/env python3
"""Tests for `extract_verso_fragments.py`.

Run with `python3 -m unittest discover -s site -p 'test_*.py'`.
Uses only the Python standard library.
"""

import contextlib
import io
import json
import os
import tempfile
import unittest
from unittest import mock

import extract_verso_fragments as evf


class WriteJsonTest(unittest.TestCase):

    def test_write_json_bare_filename_in_cwd(self):
        with tempfile.TemporaryDirectory() as directory:
            old_cwd = os.getcwd()
            os.chdir(directory)
            try:
                payload = {'modules': [], 'moduleDocs': {}, 'constLinks': {}}
                evf.write_json('out.json', payload)
                with open(os.path.join(directory, 'out.json'), encoding='utf-8') as f:
                    self.assertEqual(json.load(f), payload)
            finally:
                os.chdir(old_cwd)

    def test_write_json_creates_nested_parent_dirs_and_round_trips_unicode(self):
        with tempfile.TemporaryDirectory() as directory:
            target = os.path.join(directory, 'nested', 'dir', 'fragments.json')
            payload = {
                'modules': [{'name': 'FormalConjectures.Arxiv.«0911.2077»', 'url': '/a/'}],
                'moduleDocs': {'/a/': '<p>Erdős</p>'},
                'constLinks': {},
            }
            evf.write_json(target, payload)
            with open(target, encoding='utf-8') as f:
                self.assertEqual(json.load(f), payload)

    def test_write_json_rejects_directory_and_trailing_slash_without_creating_dir(self):
        with tempfile.TemporaryDirectory() as directory:
            with self.assertRaises(IsADirectoryError):
                evf.write_json(directory, {})
            trailing = os.path.join(directory, 'trailing_slash') + os.sep
            with self.assertRaises(IsADirectoryError):
                evf.write_json(trailing, {})
            self.assertFalse(os.path.exists(trailing.rstrip(os.sep)))

    def test_extract_from_html_raises_import_error_when_bs4_missing(self):
        with mock.patch.object(evf, 'BeautifulSoup', None):
            with self.assertRaisesRegex(ImportError, 'beautifulsoup4'):
                evf.extract_from_html('unused.html', '.')


class MainTest(unittest.TestCase):

    def test_main_missing_input_dir_with_bare_output_filename(self):
        with tempfile.TemporaryDirectory() as directory:
            missing_dir = os.path.join(directory, 'does-not-exist')
            old_cwd = os.getcwd()
            os.chdir(directory)
            stderr = io.StringIO()
            try:
                with mock.patch('sys.argv', ['extract_verso_fragments.py', missing_dir, 'fragments.json']):
                    with contextlib.redirect_stderr(stderr):
                        evf.main()
                with open(os.path.join(directory, 'fragments.json'), encoding='utf-8') as f:
                    self.assertEqual(
                        json.load(f),
                        {'modules': [], 'moduleDocs': {}, 'constLinks': {}},
                    )
                self.assertIn('not found, writing empty fragments', stderr.getvalue())
            finally:
                os.chdir(old_cwd)

    def test_main_missing_input_dir_with_nested_output_path(self):
        with tempfile.TemporaryDirectory() as directory:
            missing_dir = os.path.join(directory, 'does-not-exist')
            target = os.path.join(directory, 'sub', 'dir', 'fragments.json')
            stderr = io.StringIO()
            with mock.patch('sys.argv', ['extract_verso_fragments.py', missing_dir, target]):
                with contextlib.redirect_stderr(stderr):
                    evf.main()
            with open(target, encoding='utf-8') as f:
                self.assertEqual(
                    json.load(f),
                    {'modules': [], 'moduleDocs': {}, 'constLinks': {}},
                )
            self.assertIn('not found, writing empty fragments', stderr.getvalue())

    def test_main_insufficient_args_exits_one(self):
        stderr = io.StringIO()
        with mock.patch('sys.argv', ['extract_verso_fragments.py']):
            with contextlib.redirect_stderr(stderr):
                with self.assertRaises(SystemExit) as ctx:
                    evf.main()
        self.assertEqual(ctx.exception.code, 1)
        self.assertIn('Usage:', stderr.getvalue())


class DiscoveryHelpersTest(unittest.TestCase):

    def test_walk_html_files_finds_nested_index_html_only(self):
        with tempfile.TemporaryDirectory() as directory:
            nested = os.path.join(directory, 'FormalConjectures', 'Wikipedia')
            os.makedirs(nested)
            expected = {
                os.path.join(directory, 'index.html'),
                os.path.join(nested, 'index.html'),
            }
            ignored = {
                os.path.join(directory, 'other.html'),
                os.path.join(nested, 'style.css'),
            }
            for path in expected | ignored:
                with open(path, 'w', encoding='utf-8') as f:
                    f.write('test')
            self.assertEqual(set(evf.walk_html_files(directory)), expected)

    def test_module_name_re_matches_valid_and_rejects_invalid_titles(self):
        valid = [
            'FormalConjectures',
            'FormalConjectures.ErdosProblems.«1»',
            'FormalConjectures.Arxiv.«0911.2077».Thm',
            "Foo.Bar'",
            '_Internal.Mod_2',
        ]
        invalid = [
            '',
            '123.Invalid',
            'Search Results',
            'FormalConjectures / Browse',
            'Bad-Name',
        ]
        for title in valid:
            self.assertIsNotNone(evf.MODULE_NAME_RE.match(title), title)
        for title in invalid:
            self.assertIsNone(evf.MODULE_NAME_RE.match(title), title)


if __name__ == '__main__':
    unittest.main()
