import unittest

import numpy as np

from scripts.generate_book_figures import (
    exact_level_region_pixels,
    heatmap_pixels,
    image_orientation,
)


class HeatmapRenderingTests(unittest.TestCase):
    def test_endpoint_grid_renders_one_pixel_per_sample_coordinate(self) -> None:
        values = np.zeros((501, 501), dtype=np.int16)
        stops = [(0.0, (0, 0, 0)), (1.0, (255, 255, 255))]

        pixels = heatmap_pixels(
            image_orientation(values),
            0,
            1,
            stops,
            upscale=3,
        )

        self.assertEqual(pixels.shape, (1501, 1501, 3))

    def test_symmetric_atlas_renders_symmetric_diagonal_blocks(self) -> None:
        axis = np.arange(501, dtype=np.int16)
        values = axis[:, None] + axis[None, :]
        stops = [(0.0, (0, 0, 0)), (1.0, (255, 255, 255))]

        pixels = heatmap_pixels(
            image_orientation(values),
            int(values.min()),
            int(values.max()),
            stops,
            upscale=3,
        )
        reflected = np.flipud(np.fliplr(pixels)).transpose(1, 0, 2)

        np.testing.assert_array_equal(pixels, reflected)

    def test_exact_region_pixels_mark_exact_and_possible_cells(self) -> None:
        lower = np.zeros((101, 101), dtype=np.int16)
        upper = np.zeros((101, 101), dtype=np.int16)
        lower[20, 30] = 2
        upper[20, 30] = 2
        lower[21, 30] = 1
        upper[21, 30] = 3

        pixels = exact_level_region_pixels(lower, upper, 2, upscale=1)

        self.assertEqual(tuple(pixels[70, 20]), (34, 110, 142))
        self.assertEqual(tuple(pixels[70, 21]), (255, 220, 146))


if __name__ == "__main__":
    unittest.main()
