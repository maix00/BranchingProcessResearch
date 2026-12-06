import importlib.util
from pathlib import Path
import subprocess
import tempfile
import tomllib
import unittest
from unittest.mock import patch

SCRIPTS = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('literature_runner', SCRIPTS / 'run-literature-proof-tests.py')
runner = importlib.util.module_from_spec(spec)
spec.loader.exec_module(runner)


class LiteratureProofRunnerTests(unittest.TestCase):
    def setUp(self):
        self.expected = patch.object(runner, 'expected_declarations',
                                     side_effect=lambda path, category: (path.stem,))
        self.expected.start()
        self.addCleanup(self.expected.stop)

    def entry(self, name):
        return {'module': f'LiteratureProofTest.Citation.{name}',
                'source_correspondence': 'Recorded reference steps and assumptions.'}

    def test_invalid_path_cannot_escape_advisory_root(self):
        for module in ['Probability.Result', 'LiteratureProofTest.Citation...Escape',
                       'LiteratureProofTest.Citation/Outside.Result']:
            with self.subTest(module=module), self.assertRaises(ValueError):
                runner.validated_entry_path(module)

    def test_failure_does_not_prevent_another_entry_from_reporting(self):
        calls = []

        def run(command, **kwargs):
            calls.append(command)
            if command[:2] == ['lake', 'build'] and command[-1].endswith('.Broken'):
                return subprocess.CompletedProcess(command, 1, 'compile failure', '')
            if command[:2] == ['lake', 'build']:
                return subprocess.CompletedProcess(command, 0, '', '')
            return subprocess.CompletedProcess(command, 0,
                "'Good' depends on axioms: [propext, Classical.choice, Quot.sound]\n", '')

        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory)
            failed = runner.check_entry(self.entry('Broken'), output, run)
            passed = runner.check_entry(self.entry('Good'), output, run)
            self.assertEqual(failed['status'], 'compilation_failed')
            self.assertEqual(passed['status'], 'mechanical_checks_passed')
            self.assertIn('compile failure', Path(failed['log']).read_text())
        self.assertEqual(len(calls), 3)

    def test_unproved_axiom_is_reported_even_when_lean_compiles(self):
        def run(command, **kwargs):
            return subprocess.CompletedProcess(command, 0,
                "'Bad' depends on axioms: [sorryAx]\n", '')

        with tempfile.TemporaryDirectory() as directory:
            result = runner.check_entry(self.entry('Bad'), Path(directory), run)
        self.assertEqual(result['status'], 'axiom_audit_failed')

    def test_research_owns_its_default_build_target(self):
        config = tomllib.loads((runner.ROOT / 'lakefile.toml').read_text())
        self.assertEqual(config['defaultTargets'], ['LiteratureProofTest'])
        self.assertFalse((runner.ROOT / 'BranchProc').exists())
        self.assertTrue(any(lib['name'] == 'LiteratureProofTest' for lib in config['lean_lib']))
        workflow = (runner.ROOT / '.github/workflows/literature-proofs.yml').read_text()
        # Optional cache retrieval must not weaken proof verification.
        steps = workflow.split('\n      - ')
        proof_workflow = '\n      - '.join(step for step in steps if not (
            (step.startswith('uses: actions/download-artifact@')
             and '\n        id: dependency-download\n' in step)
            or (step.startswith('name: Restore pinned Mathlib from its upstream cache\n')
                and step.rstrip().endswith('run: lake exe cache get'))))
        self.assertIn('run: python3 scripts/check.py', proof_workflow)
        self.assertIn('run: python3 scripts/check-result-interface.py', proof_workflow)
        self.assertNotIn('continue-on-error: true', proof_workflow)
        self.assertNotIn('needs:', workflow)


if __name__ == '__main__':
    unittest.main()
