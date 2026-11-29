"""Regression tests for the conformance runners, without external tools."""

import contextlib
import io
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import test_component_parser
import test_parser


class RunnerTests(unittest.TestCase):
    def run_wit(self, files, return_codes):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name in files:
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("package test:example;")
            results = [
                subprocess.CompletedProcess([], code) for code in return_codes
            ]
            output = io.StringIO()
            with (
                patch.object(test_parser, "WIT_TESTS", root),
                patch.object(test_parser.shutil, "which", return_value="wc-tools"),
                patch.object(test_parser.subprocess, "run", side_effect=results),
                contextlib.redirect_stdout(output),
            ):
                status = test_parser.main()
            return status, output.getvalue()

    def test_wit_mismatch_fails(self):
        status, _ = self.run_wit(["good.wit"], [1])
        self.assertEqual(status, 1)

    def test_wit_unexpected_acceptance_fails(self):
        status, _ = self.run_wit(["parse-fail/bad.wit"], [0])
        self.assertEqual(status, 1)

    def test_wit_counts_only_executed_cases(self):
        status, output = self.run_wit(
            ["good.wit", "parse-fail/multi/root.wit",
             "parse-fail/multi/dependency.wit"],
            [0, 1],
        )
        self.assertEqual(status, 0)
        self.assertIn("2/2 correct (100.0%)", output)

    def test_wit_empty_test_plan_fails(self):
        status, output = self.run_wit(
            ["parse-fail/multi/dependency.wit"], [],
        )
        self.assertEqual(status, 1)
        self.assertIn("no runnable", output)

    def run_component(self, name, return_codes):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            path = root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("(component)")
            results = [
                subprocess.CompletedProcess([], code) for code in return_codes
            ]
            with (
                patch.object(test_component_parser, "REPO_ROOT", root),
                patch.object(test_component_parser, "WIT_COMPONENT_TESTS", root),
                patch.object(test_component_parser.shutil, "which",
                             return_value="tool"),
                patch.object(test_component_parser.subprocess, "run",
                             side_effect=results) as run,
                contextlib.redirect_stdout(io.StringIO()),
            ):
                status = test_component_parser.main()
                return status, run.call_count

    def test_component_mismatch_fails(self):
        status, calls = self.run_component("good.wat", [0, 1])
        self.assertEqual(status, 1)
        self.assertEqual(calls, 2)

    def test_component_acceptance_passes(self):
        status, calls = self.run_component("good.wat", [0, 0])
        self.assertEqual(status, 0)
        self.assertEqual(calls, 2)

    def test_component_empty_test_plan_fails(self):
        status, calls = self.run_component(
            "parse-fail/multi/dependency.wat", [],
        )
        self.assertEqual(status, 1)
        self.assertEqual(calls, 0)

    def test_component_expected_binary_rejection_passes(self):
        status, calls = self.run_component("parse-fail/bad.wat", [0, 1])
        self.assertEqual(status, 0)
        self.assertEqual(calls, 2)

    def test_assembly_failure_cannot_pass_negative_test(self):
        status, calls = self.run_component("parse-fail/bad.wat", [1])
        self.assertEqual(status, 1)
        self.assertEqual(calls, 1)


if __name__ == "__main__":
    unittest.main()
