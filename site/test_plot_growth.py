#!/usr/bin/env python3
"""Tests for the Lean file counts behind the growth plot."""

import contextlib
import os
import subprocess
import tempfile
import unittest
from datetime import datetime

import plot_growth

START = 1_750_000_000
BEFORE_START = datetime.fromtimestamp(START - 1).isoformat()


def git(*args, timestamp=START):
    date = f'{timestamp} +0000'
    subprocess.run(
        ['git', '-c', 'user.name=Test', '-c', 'user.email=test@example.com',
         '-c', 'commit.gpgsign=false', '-c', 'core.hooksPath=', *args],
        env={**os.environ, 'GIT_AUTHOR_DATE': date, 'GIT_COMMITTER_DATE': date},
        capture_output=True, check=True,
    )


def write(path, text=''):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w', encoding='utf-8') as f:
        f.write(text)


def commit(timestamp):
    git('add', '-A')
    git('commit', '--allow-empty', '-m', 'commit', timestamp=timestamp)


def row(timestamp, count):
    return [datetime.fromtimestamp(timestamp), count]


class CountLeanFilesTest(unittest.TestCase):

    def setUp(self):
        # Cleanups run in reverse, so the directory is left before it is removed.
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.enterContext(contextlib.chdir(directory.name))
        git('init', '-b', 'main')

    def test_linear_history(self):
        write('FormalConjectures/A.lean', 'a')
        write('FormalConjectures/ForMathlib/Skipped.lean')
        write('Other/Skipped.lean')
        commit(START)
        write('FormalConjectures/Sub/B.lean', 'b')
        write('FormalConjectures/C.lean', 'c')
        commit(START + 1)
        write('FormalConjectures/A.lean', 'edited')
        commit(START + 2)
        commit(START + 3)
        os.remove('FormalConjectures/A.lean')
        commit(START + 4)
        git('mv', 'FormalConjectures/C.lean', 'FormalConjectures/ForMathlib/C.lean')
        commit(START + 5)
        write('FormalConjectures/README.md')
        commit(START + 6)

        self.assertEqual(plot_growth.count_lean_files(BEFORE_START), [
            row(START + 6, 1),
            row(START + 5, 1),
            row(START + 4, 2),
            row(START + 3, 3),
            row(START + 2, 3),
            row(START + 1, 3),
            row(START, 1),
        ])

    def test_merge_counts_both_sides_and_its_own_changes(self):
        write('FormalConjectures/Root.lean')
        commit(START)
        git('checkout', '-b', 'side')
        write('FormalConjectures/Side1.lean')
        write('FormalConjectures/Side2.lean')
        commit(START + 1)
        git('checkout', 'main')
        write('FormalConjectures/Main.lean')
        commit(START + 2)
        git('merge', '--no-ff', '--no-commit', 'side')
        write('FormalConjectures/Merge1.lean')
        write('FormalConjectures/Merge2.lean')
        os.remove('FormalConjectures/Root.lean')
        commit(START + 3)

        self.assertEqual(plot_growth.count_lean_files(BEFORE_START), [
            row(START + 3, 5),
            row(START + 2, 2),
            row(START + 1, 3),
            row(START, 1),
        ])

    def test_child_dated_before_its_parent(self):
        write('FormalConjectures/Root.lean')
        commit(START)
        write('FormalConjectures/Parent.lean')
        commit(START + 20)
        git('checkout', '-b', 'side')
        write('FormalConjectures/Side.lean')
        commit(START + 25)
        git('checkout', 'main')
        write('FormalConjectures/Child.lean')
        commit(START + 10)
        git('merge', '--no-ff', '--no-commit', 'side')
        commit(START + 30)

        # The side branch leads `git log` to the parent before it lists the older child.
        self.assertEqual(plot_growth.count_lean_files(BEFORE_START), [
            row(START + 30, 4),
            row(START + 25, 3),
            row(START + 20, 2),
            row(START + 10, 3),
            row(START, 1),
        ])

    def test_start_date_is_exclusive(self):
        write('FormalConjectures/A.lean')
        commit(START)
        write('FormalConjectures/B.lean')
        commit(START + 1)

        start_date = datetime.fromtimestamp(START).isoformat()
        self.assertEqual(plot_growth.count_lean_files(start_date), [row(START + 1, 2)])


class GetFileCountsOverTimeTest(unittest.TestCase):

    def test_columns_must_be_a_list_of_length_two(self):
        for columns in (['Date'], ['Date', 'File Count', 'Extra'], ('Date', 'File Count')):
            with self.subTest(columns=columns), self.assertRaisesRegex(ValueError, 'columns'):
                plot_growth.get_file_counts_over_time('2025-05-28', columns)


if __name__ == '__main__':
    unittest.main()
