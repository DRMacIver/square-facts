import unittest

from scripts.merge_atlas_csv import merge_row, merge_tables


def row(
    lower: int,
    upper: int,
    lower_source: str,
    upper_source: str,
    a_index: int = 120,
    b_index: int = 299,
) -> dict[str, str]:
    return {
        "a": f"{a_index / 100:.2f}",
        "b": f"{b_index / 100:.2f}",
        "a_index": str(a_index),
        "b_index": str(b_index),
        "lower": str(lower),
        "upper": str(upper),
        "gap": str(upper - lower),
        "lower_source": lower_source,
        "upper_source": upper_source,
    }


class AtlasCsvMergeTests(unittest.TestCase):
    def test_merge_row_keeps_strongest_bounds_and_sources(self) -> None:
        merged = merge_row(
            row(1, 4, "ancestor-lower", "ancestor-upper"),
            row(2, 4, "current-lower", "ancestor-upper"),
            row(1, 3, "ancestor-lower", "other-upper"),
        )

        self.assertEqual(merged["lower"], "2")
        self.assertEqual(merged["upper"], "3")
        self.assertEqual(merged["gap"], "1")
        self.assertEqual(merged["lower_source"], "current-lower")
        self.assertEqual(merged["upper_source"], "other-upper")

    def test_merge_row_prefers_other_source_for_equal_bounds(self) -> None:
        merged = merge_row(
            row(2, 2, "ancestor-lower", "ancestor-upper"),
            row(2, 2, "current-lower", "current-upper"),
            row(2, 2, "other-lower", "other-upper"),
        )

        self.assertEqual(merged["lower_source"], "other-lower")
        self.assertEqual(merged["upper_source"], "other-upper")

    def test_merge_tables_rejects_inconsistent_combined_bounds(self) -> None:
        header = [
            "a",
            "b",
            "a_index",
            "b_index",
            "lower",
            "upper",
            "gap",
            "lower_source",
            "upper_source",
        ]
        with self.assertRaisesRegex(ValueError, "inconsistent"):
            merge_tables(
                header,
                {(120, 299): row(1, 3, "ancestor-lower", "ancestor-upper")},
                {(120, 299): row(4, 4, "current-lower", "current-upper")},
                {(120, 299): row(1, 2, "other-lower", "other-upper")},
            )


if __name__ == "__main__":
    unittest.main()
