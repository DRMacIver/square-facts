import json
import sys
from pathlib import Path
from types import SimpleNamespace

sys.path.append(str(Path(__file__).resolve().parents[1] / "scripts"))

from run_strip_cert_shards import (
    apply_resume_from_coverage,
    certified_interval_from_summary,
    coverage_from_existing_shards,
    merge_intervals,
)


def write_shard(path: Path, **fields: object) -> None:
    data = {
        "count": 5,
        "width": 0.43,
        "height": 3.93,
        "start_case": 1,
        "cases": 1,
        "status": "Certified",
    }
    data.update(fields)
    path.write_text(json.dumps(data), encoding="utf-8")


def test_certified_interval_uses_prefix_before_unknown_case() -> None:
    assert certified_interval_from_summary(
        {"start_case": 101, "cases": 7, "status": "UnknownMaxNodes"}
    ) == (101, 106)
    assert (
        certified_interval_from_summary(
            {"start_case": 101, "cases": 1, "status": "UnknownMaxNodes"}
        )
        is None
    )
    assert certified_interval_from_summary(
        {"start_case": 101, "cases": 7, "status": "Certified"}
    ) == (101, 107)


def test_merge_intervals_combines_overlaps_and_adjacencies() -> None:
    assert merge_intervals([(10, 12), (1, 3), (4, 5), (12, 14)]) == [
        (1, 5),
        (10, 14),
    ]


def test_coverage_from_existing_shards_merges_matching_prefixes(tmp_path: Path) -> None:
    write_shard(tmp_path / "cases_000001_000128.json", start_case=1, cases=128)
    write_shard(
        tmp_path / "cases_000129_000256.json",
        start_case=129,
        cases=6,
        status="UnknownMaxNodes",
    )
    write_shard(
        tmp_path / "cases_000200_000200.json",
        start_case=200,
        cases=1,
    )
    write_shard(
        tmp_path / "cases_wrong_target.json",
        count=4,
        start_case=1,
        cases=8192,
    )
    args = SimpleNamespace(count=5, width=0.43, height=3.93, out_dir=tmp_path)

    coverage = coverage_from_existing_shards(args)

    assert coverage["shard_files"] == 3
    assert coverage["unknown_shard_files"] == 1
    assert coverage["certified_cases"] == 134
    assert coverage["intervals"] == [
        {"start_case": 1, "last_case": 133, "cases": 133},
        {"start_case": 200, "last_case": 200, "cases": 1},
    ]
    assert coverage["first_uncovered_case"] == 134


def test_apply_resume_from_coverage_sets_first_uncovered_case(tmp_path: Path) -> None:
    write_shard(tmp_path / "cases_000001_000128.json", start_case=1, cases=128)
    write_shard(tmp_path / "cases_000129_000256.json", start_case=129, cases=10)
    args = SimpleNamespace(
        count=5,
        width=0.43,
        height=3.93,
        out_dir=tmp_path,
        start_case=1,
        last_case=8192,
        resume_from_coverage=True,
    )

    assert apply_resume_from_coverage(args)
    assert args.start_case == 139


def test_apply_resume_from_coverage_reports_no_work_past_last_case(
    tmp_path: Path,
) -> None:
    write_shard(tmp_path / "cases_000001_000128.json", start_case=1, cases=128)
    args = SimpleNamespace(
        count=5,
        width=0.43,
        height=3.93,
        out_dir=tmp_path,
        start_case=1,
        last_case=100,
        resume_from_coverage=True,
    )

    assert not apply_resume_from_coverage(args)
