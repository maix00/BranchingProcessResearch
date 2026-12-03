#!/usr/bin/env python3
"""Regenerate the committed standalone Challenge/project, never Solution's proofs.

The ordinary nested project uses a contained parent Research dependency. The
parent does not require this project, so no Lake dependency cycle is introduced.
Only the two Challenge comparison targets intentionally contain placeholders.
"""
from pathlib import Path
import argparse
import json

parser=argparse.ArgumentParser()
parser.add_argument('--check',action='store_true',help='Check tracked generated files without editing')
args=parser.parse_args()
source=Path(__file__).resolve().parent
root=source.parents[1]
definitions=(source/'Definitions.lean').read_text()
solution=(source/'Solution.lean').read_text()
statements=[]
for name in ['tendsto_eLpNorm_one_minimumPosition_sub_linear_drift','exists_speed_with_drift_logSq_limit']:
    start=solution.index('public theorem '+name+'\n')
    end=solution.index(' := by',start)
    doc=solution.rfind('/--',0,start)
    doc_end=solution.index('-/',doc)+2
    assert not solution[doc_end:start].strip()
    statements.append(solution[doc:end]+' := by\n  sorry\n')
challenge=definitions+'''\n-- Comparison targets only; these two placeholders are not Solution proofs.
namespace BranchProc.Research.NBranchingRandomWalk
open MeasureTheory Filter
open scoped ENNReal Topology
'''+ '\n'.join(statements)+'\nend BranchProc.Research.NBranchingRandomWalk\n'
assert len(challenge.splitlines())<=300 and len(challenge.encode())<=32*1024
assert all(line.removeprefix('public ').split()[1].startswith('Mathlib.')
           for line in challenge.splitlines() if line.startswith(('import ','public import ')))
manifest=json.loads((root/'lake-manifest.json').read_text())
manifest['name']='NBRWMinimumPositionAndSpeed'
manifest['packagesDir']='../../.lake/packages'
assert all(p['type']=='git' for p in manifest['packages'])
for p in manifest['packages']:p['inherited']=True
manifest['packages'].append(dict(type='path',scope='',name='BranchingProcessResearch',
    dir='../..',copy=False,inherited=False,manifestFile='lake-manifest.json',configFile='lakefile.toml'))
files={'Challenge.lean':challenge,'lean-toolchain':(root/'lean-toolchain').read_text(),
       'lake-manifest.json':json.dumps(manifest,indent=2)+'\n','lakefile.toml':'''name = "NBRWMinimumPositionAndSpeed"
packagesDir = "../../.lake/packages"
defaultTargets = ["Solution"]
[[require]]
name = "BranchingProcessResearch"
path = "../.."
[[lean_lib]]
name = "Challenge"
[[lean_lib]]
name = "Solution"
'''}
for name,text in files.items():
    path=source/name
    if args.check:
        assert path.is_file() and path.read_text()==text, f'Regenerate {name}'
    else:path.write_text(text)
assert (source/'Solution.lean').read_text()==solution
print(json.dumps({'selected_project':'Results/NBranchingRandomWalk',
    'challenge_lines':len(challenge.splitlines()),'challenge_bytes':len(challenge.encode()),
    'placeholders':2,'contained_dependency':'.','parent_requires_selected_project':False,
    'core_revision':next(p['rev'] for p in manifest['packages'] if p['name']=='BranchingProcess'),
    'check_only':args.check},indent=2))
