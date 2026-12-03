"""Research policy adapter; verification implementation belongs to pinned Core."""
from pathlib import Path
import importlib.util
ROOT = Path(__file__).resolve().parents[1]
CORE = ROOT / '.lake/packages/BranchingProcess'
REGISTRY = ROOT / 'scripts/lean-test-registry.json'
spec = importlib.util.spec_from_file_location('_branchproc_registry', CORE/'scripts/lean_test_registry.py')
shared = importlib.util.module_from_spec(spec)
spec.loader.exec_module(shared)
def read_registry(path=None, category=None):
    return shared.read_registry(path or REGISTRY, category)
def registry_entries(category=None):
    return shared.registry_entries(category, path=REGISTRY)
def allowed_axioms():
    return shared.allowed_axioms(REGISTRY)
def expected_declarations(path, category):
    return shared.expected_declarations(path, category, registry=REGISTRY)
