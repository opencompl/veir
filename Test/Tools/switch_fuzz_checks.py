"""Check the fuzzer's DAG guarantee and coverage of feasible switch edges."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "Tools"))
from switch_fuzz import DENSITIES, TARGETING, generate


features: set[str] = set()
widths: set[int] = set()
for seed in range(200):
    program = generate(seed, 24, 64, None, "mixed")
    assert sorted(program.layout) == list(range(len(program.blocks)))
    assert program.layout[0] == 0
    reachable = {0}
    expected = set()
    targets: dict[int, set[str]] = {}
    for index, block in enumerate(program.blocks):
        features.add(block.kind)
        if block.kind == "switch":
            widths.add(block.width)
            features.add(block.density)
            features.add(block.targeting)
        if block.tag_width:
            features.add("tag")
            assert set(block.tags) == {source for source, other in enumerate(program.blocks)
                                       if index in other.successors()}
        if block.uses:
            features.add("selector use")
        if block.weights:
            features.add("branch weights")
            assert len(block.weights) == len(block.successors())
        assert 1 <= block.width <= 64
        values = [value for value, _ in block.cases]
        assert len(values) == len(set(values))
        assert all(0 <= value < 1 << block.width for value in values)
        for target in block.successors():
            assert index < target < len(program.blocks)
            targets.setdefault(target, set()).add(block.kind)
        if len(block.successors()) > len(set(block.successors())):
            features.add("repeated edge")
        if index not in reachable or block.kind == "return":
            continue
        # Compute feasible edges without using Block.probes()/edge().
        if len(block.cases) < 1 << block.width:
            expected.add((index, 0))
            reachable.add(block.default)
        for edge, (_, target) in enumerate(block.cases, 1):
            expected.add((index, edge))
            reachable.add(target)
    features.update(program.attributes)
    if any("switch" in kinds and "goto" in kinds for kinds in targets.values()):
        features.add("goto into switch target")
    observed = set()
    for inputs, initial, expected_result in program.tests(4):
        result, edges = program.evaluate(inputs, initial)
        assert result == expected_result
        observed.update(edges)
    assert observed == expected, (seed, expected - observed, observed - expected)

assert features >= {"switch", "branch", "goto", "forward", "return", "repeated edge",
                    "goto into switch target", "tag", "selector use", "branch weights",
                    "optsize", "minsize", '"no-jump-tables"="true"', *DENSITIES, *TARGETING}
assert widths >= {1, 3, 31, 32, 63, 64}
# Boundary configurations must also terminate and retain unique cases.
for width in (1, 3, 64):
    for density in DENSITIES:
        for limit in (0, 1, 64):
            program = generate(123, 3, limit, (width,), density)
            for block in program.blocks:
                assert len(block.cases) <= min(limit, 1 << block.width)
                assert len({case for case, _ in block.cases}) == len(block.cases)
            assert program.tests(0)
# With --max-cases 0 no block has a case, so branches must become gotos.
for seed in range(50):
    program = generate(seed, 24, 0, None, "mixed")
    assert all(block.kind != "branch" and not block.cases for block in program.blocks), seed
print("switch fuzzer invariants and edge coverage passed")
