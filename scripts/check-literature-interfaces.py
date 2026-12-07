#!/usr/bin/env python3
"""Verify independent source statements against the immutable public Core pin."""
from pathlib import Path
import argparse
import json
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def run(command):
    result = subprocess.run(command, cwd=ROOT, text=True, capture_output=True)
    if result.returncode:
        print(result.stdout + result.stderr, flush=True)
        result.check_returncode()
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output-dir', type=Path, default=Path('.lake/literature-interfaces'))
    args = parser.parse_args()
    output = ROOT / args.output_dir
    output.mkdir(parents=True, exist_ok=True)
    packages = json.loads((ROOT / 'lake-manifest.json').read_text())['packages']
    pin = next(p['rev'] for p in packages if p['name'] == 'BranchingProcess')
    core = ROOT / '.lake/packages/BranchingProcess'
    assert run(['git', '-C', str(core), 'rev-parse', 'HEAD']).stdout.strip() == pin
    entries = []
    for path in sorted((ROOT / 'LiteratureProofTest').glob('**/comparator.json')):
        metadata = json.loads(path.read_text())
        assert metadata['core_revision'] == pin, path
        assert f'core_revision: {pin}' in path.with_name('formalization.yaml').read_text(), path
        challenge = path.with_name('Challenge.lean').read_text()
        imports = re.findall(r'^(?:public )?import (\S+)', challenge, re.M)
        assert not any(x.endswith('.Solution') for x in imports), path
        assert not set(imports).intersection(metadata['forbidden_challenge_imports']), path
        assert not re.search(r'\bsorry\b|^\s*(?:public\s+)?axiom\s', challenge, re.M), path
        for name in ['Solution', 'Comparator']:
            source = path.with_name(name + '.lean').read_text()
            assert not re.search(r'\bsorry\b|^\s*(?:public\s+)?axiom\s', source, re.M), path
        entries.append((path, metadata))
    assert entries, 'No source comparison interfaces discovered'
    build = run(['lake', 'build', *[m['comparator_module'] for _, m in entries]])
    (output / 'build.log').write_text(build.stdout + build.stderr)
    reports = []
    for path, metadata in entries:
        result = run(['lake', 'env', 'lean', str(path.with_name('Comparator.lean'))])
        log = output / (metadata['comparator_module'] + '.log')
        log.write_text(result.stdout + result.stderr)
        # The reviewed axiom allowlist stays with Core's existing validator.
        audit = run(['python3', str(core / 'scripts/check-lean-axioms.py'), str(log),
                     '--expected', *metadata['theorem_names']])
        reports.append({'source': metadata['source_version'],
                        'scope': metadata['source_result'],
                        'module': metadata['comparator_module'],
                        'theorems': metadata['theorem_names'],
                        'axioms': audit.stdout.strip(), 'status': 'passed'})
        print(metadata['comparator_module'] + ': passed', flush=True)
    report = {'core_revision': pin, 'comparisons': reports,
              'external_registration': False}
    (output / 'report.json').write_text(json.dumps(report, indent=2) + '\n')
    print(f'{len(entries)} source groups; {sum(len(m["theorem_names"]) for _, m in entries)} explicit statements verified.')


if __name__ == '__main__':
    main()
