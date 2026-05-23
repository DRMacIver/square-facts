import unittest

import numpy as np

from scripts.generate_book_figures import (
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


if __name__ == "__main__":
    unittest.main()
