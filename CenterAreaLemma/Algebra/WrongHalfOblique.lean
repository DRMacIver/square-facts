import Mathlib

noncomputable section

namespace CenterAreaLemma

set_option maxRecDepth 2000
set_option maxHeartbeats 5000000

def wrongHalf_oblique_o2_discriminant_poly (u v : ℝ) : ℝ :=
  7 * v ^ 2 +
    -10 * v ^ 3 +
    v ^ 4 +
    4 * v ^ 5 +
    -7 * v ^ 6 +
    6 * v ^ 7 +
    -v ^ 8 +
    4 * u * v +
    -5 * u * v ^ 2 +
    34 * u * v ^ 3 +
    -27 * u * v ^ 4 +
    -12 * u * v ^ 5 +
    25 * u * v ^ 6 +
    -26 * u * v ^ 7 +
    7 * u * v ^ 8 +
    -4 * u ^ 2 * v +
    (81 / 4 : ℝ) * u ^ 2 * v ^ 2 +
    (-87 / 2 : ℝ) * u ^ 2 * v ^ 3 +
    (287 / 4 : ℝ) * u ^ 2 * v ^ 4 +
    -5 * u ^ 2 * v ^ 5 +
    (-177 / 4 : ℝ) * u ^ 2 * v ^ 6 +
    (105 / 2 : ℝ) * u ^ 2 * v ^ 7 +
    (-79 / 4 : ℝ) * u ^ 2 * v ^ 8 +
    7 * u ^ 3 * v +
    (-51 / 2 : ℝ) * u ^ 3 * v ^ 2 +
    60 * u ^ 3 * v ^ 3 +
    (-201 / 2 : ℝ) * u ^ 3 * v ^ 4 +
    48 * u ^ 3 * v ^ 5 +
    (85 / 2 : ℝ) * u ^ 3 * v ^ 6 +
    -67 * u ^ 3 * v ^ 7 +
    (63 / 2 : ℝ) * u ^ 3 * v ^ 8 +
    -6 * u ^ 4 * v +
    (475 / 16 : ℝ) * u ^ 4 * v ^ 2 +
    (-581 / 8 : ℝ) * u ^ 4 * v ^ 3 +
    (1773 / 16 : ℝ) * u ^ 4 * v ^ 4 +
    (-339 / 4 : ℝ) * u ^ 4 * v ^ 5 +
    (-235 / 16 : ℝ) * u ^ 4 * v ^ 6 +
    (475 / 8 : ℝ) * u ^ 4 * v ^ 7 +
    (-525 / 16 : ℝ) * u ^ 4 * v ^ 8 +
    (21 / 4 : ℝ) * u ^ 5 * v +
    (-463 / 16 : ℝ) * u ^ 5 * v ^ 2 +
    (555 / 8 : ℝ) * u ^ 5 * v ^ 3 +
    (-1785 / 16 : ℝ) * u ^ 5 * v ^ 4 +
    98 * u ^ 5 * v ^ 5 +
    (-297 / 16 : ℝ) * u ^ 5 * v ^ 6 +
    (-285 / 8 : ℝ) * u ^ 5 * v ^ 7 +
    (385 / 16 : ℝ) * u ^ 5 * v ^ 8 +
    (-15 / 4 : ℝ) * u ^ 6 * v +
    (1389 / 64 : ℝ) * u ^ 6 * v ^ 2 +
    (-1911 / 32 : ℝ) * u ^ 6 * v ^ 3 +
    (6195 / 64 : ℝ) * u ^ 6 * v ^ 4 +
    (-1477 / 16 : ℝ) * u ^ 6 * v ^ 5 +
    (2451 / 64 : ℝ) * u ^ 6 * v ^ 6 +
    (345 / 32 : ℝ) * u ^ 6 * v ^ 7 +
    (-803 / 64 : ℝ) * u ^ 6 * v ^ 8 +
    (35 / 16 : ℝ) * u ^ 7 * v +
    -15 * u ^ 7 * v ^ 2 +
    (689 / 16 : ℝ) * u ^ 7 * v ^ 3 +
    (-577 / 8 : ℝ) * u ^ 7 * v ^ 4 +
    (1199 / 16 : ℝ) * u ^ 7 * v ^ 5 +
    (-327 / 8 : ℝ) * u ^ 7 * v ^ 6 +
    (73 / 16 : ℝ) * u ^ 7 * v ^ 7 +
    4 * u ^ 7 * v ^ 8 +
    (-5 / 4 : ℝ) * u ^ 8 * v +
    (2181 / 256 : ℝ) * u ^ 8 * v ^ 2 +
    (-3351 / 128 : ℝ) * u ^ 8 * v ^ 3 +
    (12067 / 256 : ℝ) * u ^ 8 * v ^ 4 +
    (-3301 / 64 : ℝ) * u ^ 8 * v ^ 5 +
    (8331 / 256 : ℝ) * u ^ 8 * v ^ 6 +
    (-1199 / 128 : ℝ) * u ^ 8 * v ^ 7 +
    (29 / 256 : ℝ) * u ^ 8 * v ^ 8 +
    (35 / 64 : ℝ) * u ^ 9 * v +
    (-1075 / 256 : ℝ) * u ^ 9 * v ^ 2 +
    (1791 / 128 : ℝ) * u ^ 9 * v ^ 3 +
    (-6685 / 256 : ℝ) * u ^ 9 * v ^ 4 +
    (1917 / 64 : ℝ) * u ^ 9 * v ^ 5 +
    (-5353 / 256 : ℝ) * u ^ 9 * v ^ 6 +
    (1001 / 128 : ℝ) * u ^ 9 * v ^ 7 +
    (-279 / 256 : ℝ) * u ^ 9 * v ^ 8 +
    (-15 / 64 : ℝ) * u ^ 10 * v +
    (1891 / 1024 : ℝ) * u ^ 10 * v ^ 2 +
    (-3197 / 512 : ℝ) * u ^ 10 * v ^ 3 +
    (12477 / 1024 : ℝ) * u ^ 10 * v ^ 4 +
    (-3775 / 256 : ℝ) * u ^ 10 * v ^ 5 +
    (11149 / 1024 : ℝ) * u ^ 10 * v ^ 6 +
    (-2301 / 512 : ℝ) * u ^ 10 * v ^ 7 +
    (819 / 1024 : ℝ) * u ^ 10 * v ^ 8 +
    (21 / 256 : ℝ) * u ^ 11 * v +
    (-335 / 512 : ℝ) * u ^ 11 * v ^ 2 +
    (303 / 128 : ℝ) * u ^ 11 * v ^ 3 +
    (-2477 / 512 : ℝ) * u ^ 11 * v ^ 4 +
    (767 / 128 : ℝ) * u ^ 11 * v ^ 5 +
    (-2319 / 512 : ℝ) * u ^ 11 * v ^ 6 +
    (499 / 256 : ℝ) * u ^ 11 * v ^ 7 +
    (-189 / 512 : ℝ) * u ^ 11 * v ^ 8 +
    (-3 / 128 : ℝ) * u ^ 12 * v +
    (857 / 4096 : ℝ) * u ^ 12 * v ^ 2 +
    (-1567 / 2048 : ℝ) * u ^ 12 * v ^ 3 +
    (6383 / 4096 : ℝ) * u ^ 12 * v ^ 4 +
    (-1993 / 1024 : ℝ) * u ^ 12 * v ^ 5 +
    (6119 / 4096 : ℝ) * u ^ 12 * v ^ 6 +
    (-1327 / 2048 : ℝ) * u ^ 12 * v ^ 7 +
    (497 / 4096 : ℝ) * u ^ 12 * v ^ 8 +
    (7 / 1024 : ℝ) * u ^ 13 * v +
    (-217 / 4096 : ℝ) * u ^ 13 * v ^ 2 +
    (389 / 2048 : ℝ) * u ^ 13 * v ^ 3 +
    (-1615 / 4096 : ℝ) * u ^ 13 * v ^ 4 +
    (255 / 512 : ℝ) * u ^ 13 * v ^ 5 +
    (-1543 / 4096 : ℝ) * u ^ 13 * v ^ 6 +
    (321 / 2048 : ℝ) * u ^ 13 * v ^ 7 +
    (-113 / 4096 : ℝ) * u ^ 13 * v ^ 8 +
    (-1 / 1024 : ℝ) * u ^ 14 * v +
    (159 / 16384 : ℝ) * u ^ 14 * v ^ 2 +
    (-309 / 8192 : ℝ) * u ^ 14 * v ^ 3 +
    (1265 / 16384 : ℝ) * u ^ 14 * v ^ 4 +
    (-375 / 4096 : ℝ) * u ^ 14 * v ^ 5 +
    (1041 / 16384 : ℝ) * u ^ 14 * v ^ 6 +
    (-197 / 8192 : ℝ) * u ^ 14 * v ^ 7 +
    (63 / 16384 : ℝ) * u ^ 14 * v ^ 8 +
    (1 / 4096 : ℝ) * u ^ 15 * v +
    (-7 / 4096 : ℝ) * u ^ 15 * v ^ 2 +
    (21 / 4096 : ℝ) * u ^ 15 * v ^ 3 +
    (-35 / 4096 : ℝ) * u ^ 15 * v ^ 4 +
    (35 / 4096 : ℝ) * u ^ 15 * v ^ 5 +
    (-21 / 4096 : ℝ) * u ^ 15 * v ^ 6 +
    (7 / 4096 : ℝ) * u ^ 15 * v ^ 7 +
    (-1 / 4096 : ℝ) * u ^ 15 * v ^ 8

def wrongHalf_oblique_o2_discriminant_poly_bern (u v : ℝ) : ℝ :=
  7 * (1 - u) ^ 15 * v ^ 2 * (1 - v) ^ 6 +
    32 * (1 - u) ^ 15 * v ^ 3 * (1 - v) ^ 5 +
    56 * (1 - u) ^ 15 * v ^ 4 * (1 - v) ^ 4 +
    48 * (1 - u) ^ 15 * v ^ 5 * (1 - v) ^ 3 +
    16 * (1 - u) ^ 15 * v ^ 6 * (1 - v) ^ 2 +
    4 * u * (1 - u) ^ 14 * v * (1 - v) ^ 7 +
    128 * u * (1 - u) ^ 14 * v ^ 2 * (1 - v) ^ 6 +
    568 * u * (1 - u) ^ 14 * v ^ 3 * (1 - v) ^ 5 +
    1048 * u * (1 - u) ^ 14 * v ^ 4 * (1 - v) ^ 4 +
    980 * u * (1 - u) ^ 14 * v ^ 5 * (1 - v) ^ 3 +
    416 * u * (1 - u) ^ 14 * v ^ 6 * (1 - v) ^ 2 +
    48 * u * (1 - u) ^ 14 * v ^ 7 * (1 - v) +
    52 * u ^ 2 * (1 - u) ^ 13 * v * (1 - v) ^ 7 +
    (4197 / 4 : ℝ) * u ^ 2 * (1 - u) ^ 13 * v ^ 2 * (1 - v) ^ 6 +
    4586 * u ^ 2 * (1 - u) ^ 13 * v ^ 3 * (1 - v) ^ 5 +
    8810 * u ^ 2 * (1 - u) ^ 13 * v ^ 4 * (1 - v) ^ 4 +
    8792 * u ^ 2 * (1 - u) ^ 13 * v ^ 5 * (1 - v) ^ 3 +
    4300 * u ^ 2 * (1 - u) ^ 13 * v ^ 6 * (1 - v) ^ 2 +
    784 * u ^ 2 * (1 - u) ^ 13 * v ^ 7 * (1 - v) +
    28 * u ^ 2 * (1 - u) ^ 13 * v ^ 8 +
    319 * u ^ 3 * (1 - u) ^ 12 * v * (1 - v) ^ 7 +
    (20803 / 4 : ℝ) * u ^ 3 * (1 - u) ^ 12 * v ^ 2 * (1 - v) ^ 6 +
    22544 * u ^ 3 * (1 - u) ^ 12 * v ^ 3 * (1 - v) ^ 5 +
    44704 * u ^ 3 * (1 - u) ^ 12 * v ^ 4 * (1 - v) ^ 4 +
    46937 * u ^ 3 * (1 - u) ^ 12 * v ^ 5 * (1 - v) ^ 3 +
    25272 * u ^ 3 * (1 - u) ^ 12 * v ^ 6 * (1 - v) ^ 2 +
    5780 * u ^ 3 * (1 - u) ^ 12 * v ^ 7 * (1 - v) +
    360 * u ^ 3 * (1 - u) ^ 12 * v ^ 8 +
    1222 * u ^ 4 * (1 - u) ^ 11 * v * (1 - v) ^ 7 +
    (281475 / 16 : ℝ) * u ^ 4 * (1 - u) ^ 11 * v ^ 2 * (1 - v) ^ 6 +
    (151743 / 2 : ℝ) * u ^ 4 * (1 - u) ^ 11 * v ^ 3 * (1 - v) ^ 5 +
    154283 * u ^ 4 * (1 - u) ^ 11 * v ^ 4 * (1 - v) ^ 4 +
    168684 * u ^ 4 * (1 - u) ^ 11 * v ^ 5 * (1 - v) ^ 3 +
    97437 * u ^ 4 * (1 - u) ^ 11 * v ^ 6 * (1 - v) ^ 2 +
    25672 * u ^ 4 * (1 - u) ^ 11 * v ^ 7 * (1 - v) +
    2125 * u ^ 4 * (1 - u) ^ 11 * v ^ 8 +
    (13045 / 4 : ℝ) * u ^ 5 * (1 - u) ^ 10 * v * (1 - v) ^ 7 +
    (346007 / 8 : ℝ) * u ^ 5 * (1 - u) ^ 10 * v ^ 2 * (1 - v) ^ 6 +
    (371625 / 2 : ℝ) * u ^ 5 * (1 - u) ^ 10 * v ^ 3 * (1 - v) ^ 5 +
    385414 * u ^ 5 * (1 - u) ^ 10 * v ^ 4 * (1 - v) ^ 4 +
    (870617 / 2 : ℝ) * u ^ 5 * (1 - u) ^ 10 * v ^ 5 * (1 - v) ^ 3 +
    265263 * u ^ 5 * (1 - u) ^ 10 * v ^ 6 * (1 - v) ^ 2 +
    77073 * u ^ 5 * (1 - u) ^ 10 * v ^ 7 * (1 - v) +
    7625 * u ^ 5 * (1 - u) ^ 10 * v ^ 8 +
    (25627 / 4 : ℝ) * u ^ 6 * (1 - u) ^ 9 * v * (1 - v) ^ 7 +
    (5126793 / 64 : ℝ) * u ^ 6 * (1 - u) ^ 9 * v ^ 2 * (1 - v) ^ 6 +
    (1371401 / 4 : ℝ) * u ^ 6 * (1 - u) ^ 9 * v ^ 3 * (1 - v) ^ 5 +
    (1444227 / 2 : ℝ) * u ^ 6 * (1 - u) ^ 9 * v ^ 4 * (1 - v) ^ 4 +
    (1674091 / 2 : ℝ) * u ^ 6 * (1 - u) ^ 9 * v ^ 5 * (1 - v) ^ 3 +
    (2126715 / 4 : ℝ) * u ^ 6 * (1 - u) ^ 9 * v ^ 6 * (1 - v) ^ 2 +
    165909 * u ^ 6 * (1 - u) ^ 9 * v ^ 7 * (1 - v) +
    (74217 / 4 : ℝ) * u ^ 6 * (1 - u) ^ 9 * v ^ 8 +
    (152699 / 16 : ℝ) * u ^ 7 * (1 - u) ^ 8 * v * (1 - v) ^ 7 +
    (7299305 / 64 : ℝ) * u ^ 7 * (1 - u) ^ 8 * v ^ 2 * (1 - v) ^ 6 +
    (1944017 / 4 : ℝ) * u ^ 7 * (1 - u) ^ 8 * v ^ 3 * (1 - v) ^ 5 +
    (4141149 / 4 : ℝ) * u ^ 7 * (1 - u) ^ 8 * v ^ 4 * (1 - v) ^ 4 +
    (9798477 / 8 : ℝ) * u ^ 7 * (1 - u) ^ 8 * v ^ 5 * (1 - v) ^ 3 +
    (1607107 / 2 : ℝ) * u ^ 7 * (1 - u) ^ 8 * v ^ 6 * (1 - v) ^ 2 +
    (1058159 / 4 : ℝ) * u ^ 7 * (1 - u) ^ 8 * v ^ 7 * (1 - v) +
    32325 * u ^ 7 * (1 - u) ^ 8 * v ^ 8 +
    (43757 / 4 : ℝ) * u ^ 8 * (1 - u) ^ 7 * v * (1 - v) ^ 7 +
    (32257781 / 256 : ℝ) * u ^ 8 * (1 - u) ^ 7 * v ^ 2 * (1 - v) ^ 6 +
    (8544907 / 16 : ℝ) * u ^ 8 * (1 - u) ^ 7 * v ^ 3 * (1 - v) ^ 5 +
    (36687561 / 32 : ℝ) * u ^ 8 * (1 - u) ^ 7 * v ^ 4 * (1 - v) ^ 4 +
    (22042445 / 16 : ℝ) * u ^ 8 * (1 - u) ^ 7 * v ^ 5 * (1 - v) ^ 3 +
    (7413755 / 8 : ℝ) * u ^ 8 * (1 - u) ^ 7 * v ^ 6 * (1 - v) ^ 2 +
    317747 * u ^ 8 * (1 - u) ^ 7 * v ^ 7 * (1 - v) +
    (663503 / 16 : ℝ) * u ^ 8 * (1 - u) ^ 7 * v ^ 8 +
    (619811 / 64 : ℝ) * u ^ 9 * (1 - u) ^ 6 * v * (1 - v) ^ 7 +
    (6918149 / 64 : ℝ) * u ^ 9 * (1 - u) ^ 6 * v ^ 2 * (1 - v) ^ 6 +
    (14562659 / 32 : ℝ) * u ^ 9 * (1 - u) ^ 6 * v ^ 3 * (1 - v) ^ 5 +
    (31401631 / 32 : ℝ) * u ^ 9 * (1 - u) ^ 6 * v ^ 4 * (1 - v) ^ 4 +
    (76321905 / 64 : ℝ) * u ^ 9 * (1 - u) ^ 6 * v ^ 5 * (1 - v) ^ 3 +
    (13080341 / 16 : ℝ) * u ^ 9 * (1 - u) ^ 6 * v ^ 6 * (1 - v) ^ 2 +
    289086 * u ^ 9 * (1 - u) ^ 6 * v ^ 7 * (1 - v) +
    (634361 / 16 : ℝ) * u ^ 9 * (1 - u) ^ 6 * v ^ 8 +
    (421235 / 64 : ℝ) * u ^ 10 * (1 - u) ^ 5 * v * (1 - v) ^ 7 +
    (73137007 / 1024 : ℝ) * u ^ 10 * (1 - u) ^ 5 * v ^ 2 * (1 - v) ^ 6 +
    (38174405 / 128 : ℝ) * u ^ 10 * (1 - u) ^ 5 * v ^ 3 * (1 - v) ^ 5 +
    (82430383 / 128 : ℝ) * u ^ 10 * (1 - u) ^ 5 * v ^ 4 * (1 - v) ^ 4 +
    (12614813 / 16 : ℝ) * u ^ 10 * (1 - u) ^ 5 * v ^ 5 * (1 - v) ^ 3 +
    (17535507 / 32 : ℝ) * u ^ 10 * (1 - u) ^ 5 * v ^ 6 * (1 - v) ^ 2 +
    198301 * u ^ 10 * (1 - u) ^ 5 * v ^ 7 * (1 - v) +
    (451779 / 16 : ℝ) * u ^ 10 * (1 - u) ^ 5 * v ^ 8 +
    (864125 / 256 : ℝ) * u ^ 11 * (1 - u) ^ 4 * v * (1 - v) ^ 7 +
    (36539429 / 1024 : ℝ) * u ^ 11 * (1 - u) ^ 4 * v ^ 2 * (1 - v) ^ 6 +
    (9443297 / 64 : ℝ) * u ^ 11 * (1 - u) ^ 4 * v ^ 3 * (1 - v) ^ 5 +
    (20361453 / 64 : ℝ) * u ^ 11 * (1 - u) ^ 4 * v ^ 4 * (1 - v) ^ 4 +
    (100103773 / 256 : ℝ) * u ^ 11 * (1 - u) ^ 4 * v ^ 5 * (1 - v) ^ 3 +
    (8778333 / 32 : ℝ) * u ^ 11 * (1 - u) ^ 4 * v ^ 6 * (1 - v) ^ 2 +
    (201907 / 2 : ℝ) * u ^ 11 * (1 - u) ^ 4 * v ^ 7 * (1 - v) +
    (236573 / 16 : ℝ) * u ^ 11 * (1 - u) ^ 4 * v ^ 8 +
    (161875 / 128 : ℝ) * u ^ 12 * (1 - u) ^ 3 * v * (1 - v) ^ 7 +
    (53404865 / 4096 : ℝ) * u ^ 12 * (1 - u) ^ 3 * v ^ 2 * (1 - v) ^ 6 +
    (27291639 / 512 : ℝ) * u ^ 12 * (1 - u) ^ 3 * v ^ 3 * (1 - v) ^ 5 +
    (29303225 / 256 : ℝ) * u ^ 12 * (1 - u) ^ 3 * v ^ 4 * (1 - v) ^ 4 +
    (9010893 / 64 : ℝ) * u ^ 12 * (1 - u) ^ 3 * v ^ 5 * (1 - v) ^ 3 +
    (1589021 / 16 : ℝ) * u ^ 12 * (1 - u) ^ 3 * v ^ 6 * (1 - v) ^ 2 +
    36977 * u ^ 12 * (1 - u) ^ 3 * v ^ 7 * (1 - v) +
    (88477 / 16 : ℝ) * u ^ 12 * (1 - u) ^ 3 * v ^ 8 +
    (334375 / 1024 : ℝ) * u ^ 13 * (1 - u) ^ 2 * v * (1 - v) ^ 7 +
    (6728175 / 2048 : ℝ) * u ^ 13 * (1 - u) ^ 2 * v ^ 2 * (1 - v) ^ 6 +
    (6788245 / 512 : ℝ) * u ^ 13 * (1 - u) ^ 2 * v ^ 3 * (1 - v) ^ 5 +
    (7241727 / 256 : ℝ) * u ^ 13 * (1 - u) ^ 2 * v ^ 4 * (1 - v) ^ 4 +
    (4444689 / 128 : ℝ) * u ^ 13 * (1 - u) ^ 2 * v ^ 5 * (1 - v) ^ 3 +
    (196369 / 8 : ℝ) * u ^ 13 * (1 - u) ^ 2 * v ^ 6 * (1 - v) ^ 2 +
    9207 * u ^ 13 * (1 - u) ^ 2 * v ^ 7 * (1 - v) +
    (22363 / 16 : ℝ) * u ^ 13 * (1 - u) ^ 2 * v ^ 8 +
    (53125 / 1024 : ℝ) * u ^ 14 * (1 - u) * v * (1 - v) ^ 7 +
    (8347875 / 16384 : ℝ) * u ^ 14 * (1 - u) * v ^ 2 * (1 - v) ^ 6 +
    (1037825 / 512 : ℝ) * u ^ 14 * (1 - u) * v ^ 3 * (1 - v) ^ 5 +
    (1097765 / 256 : ℝ) * u ^ 14 * (1 - u) * v ^ 4 * (1 - v) ^ 4 +
    (335389 / 64 : ℝ) * u ^ 14 * (1 - u) * v ^ 5 * (1 - v) ^ 3 +
    (118463 / 32 : ℝ) * u ^ 14 * (1 - u) * v ^ 6 * (1 - v) ^ 2 +
    1394 * u ^ 14 * (1 - u) * v ^ 7 * (1 - v) +
    (3421 / 16 : ℝ) * u ^ 14 * (1 - u) * v ^ 8 +
    (15625 / 4096 : ℝ) * u ^ 15 * v * (1 - v) ^ 7 +
    (599375 / 16384 : ℝ) * u ^ 15 * v ^ 2 * (1 - v) ^ 6 +
    (73375 / 512 : ℝ) * u ^ 15 * v ^ 3 * (1 - v) ^ 5 +
    (76825 / 256 : ℝ) * u ^ 15 * v ^ 4 * (1 - v) ^ 4 +
    (93285 / 256 : ℝ) * u ^ 15 * v ^ 5 * (1 - v) ^ 3 +
    (8213 / 32 : ℝ) * u ^ 15 * v ^ 6 * (1 - v) ^ 2 +
    (387 / 4 : ℝ) * u ^ 15 * v ^ 7 * (1 - v) +
    (239 / 16 : ℝ) * u ^ 15 * v ^ 8

theorem wrongHalf_oblique_o2_discriminant_poly_nonnegative
    (u v : ℝ)
    (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1) :
    0 ≤ wrongHalf_oblique_o2_discriminant_poly u v := by
  have hu01 : 0 ≤ 1 - u := by linarith
  have hv01 : 0 ≤ 1 - v := by linarith
  have hbern : wrongHalf_oblique_o2_discriminant_poly u v = wrongHalf_oblique_o2_discriminant_poly_bern u v := by
    dsimp [wrongHalf_oblique_o2_discriminant_poly, wrongHalf_oblique_o2_discriminant_poly_bern]
    ring_nf
  rw [hbern]
  dsimp [wrongHalf_oblique_o2_discriminant_poly_bern]
  positivity

def wrongHalf_oblique_o1_pos_yh_poly (u v : ℝ) : ℝ :=
  2 * v +
    v ^ 2 +
    (-1 / 2 : ℝ) * u * v +
    (1 / 4 : ℝ) * u ^ 2 +
    (-1 / 2 : ℝ) * u * v ^ 2 +
    v ^ 4 +
    (3 / 2 : ℝ) * u * v ^ 3 +
    (1 / 2 : ℝ) * u ^ 2 * v ^ 2 +
    (-5 / 2 : ℝ) * u * v ^ 4 +
    -3 * u ^ 2 * v ^ 3 +
    -u ^ 3 * v ^ 2 +
    (-1 / 8 : ℝ) * u ^ 4 * v +
    (9 / 4 : ℝ) * u ^ 2 * v ^ 4 +
    (7 / 4 : ℝ) * u ^ 3 * v ^ 3 +
    (3 / 16 : ℝ) * u ^ 4 * v ^ 2 +
    (-3 / 32 : ℝ) * u ^ 5 * v +
    (-1 / 64 : ℝ) * u ^ 6 +
    (-3 / 4 : ℝ) * u ^ 3 * v ^ 4 +
    (9 / 32 : ℝ) * u ^ 5 * v ^ 2 +
    (1 / 16 : ℝ) * u ^ 6 * v +
    (-1 / 16 : ℝ) * u ^ 4 * v ^ 4 +
    (-9 / 32 : ℝ) * u ^ 5 * v ^ 3 +
    (-3 / 32 : ℝ) * u ^ 6 * v ^ 2 +
    (3 / 32 : ℝ) * u ^ 5 * v ^ 4 +
    (1 / 16 : ℝ) * u ^ 6 * v ^ 3 +
    (-1 / 64 : ℝ) * u ^ 6 * v ^ 4

def wrongHalf_oblique_o1_pos_yh_poly_bern (u v : ℝ) : ℝ :=
  2 * (1 - u) ^ 6 * v * (1 - v) ^ 3 +
    7 * (1 - u) ^ 6 * v ^ 2 * (1 - v) ^ 2 +
    8 * (1 - u) ^ 6 * v ^ 3 * (1 - v) +
    4 * (1 - u) ^ 6 * v ^ 4 +
    (23 / 2 : ℝ) * u * (1 - u) ^ 5 * v * (1 - v) ^ 3 +
    40 * u * (1 - u) ^ 5 * v ^ 2 * (1 - v) ^ 2 +
    47 * u * (1 - u) ^ 5 * v ^ 3 * (1 - v) +
    22 * u * (1 - u) ^ 5 * v ^ 4 +
    (1 / 4 : ℝ) * u ^ 2 * (1 - u) ^ 4 * (1 - v) ^ 4 +
    (57 / 2 : ℝ) * u ^ 2 * (1 - u) ^ 4 * v * (1 - v) ^ 3 +
    97 * u ^ 2 * (1 - u) ^ 4 * v ^ 2 * (1 - v) ^ 2 +
    114 * u ^ 2 * (1 - u) ^ 4 * v ^ 3 * (1 - v) +
    50 * u ^ 2 * (1 - u) ^ 4 * v ^ 4 +
    u ^ 3 * (1 - u) ^ 3 * (1 - v) ^ 4 +
    39 * u ^ 3 * (1 - u) ^ 3 * v * (1 - v) ^ 3 +
    127 * u ^ 3 * (1 - u) ^ 3 * v ^ 2 * (1 - v) ^ 2 +
    (583 / 4 : ℝ) * u ^ 3 * (1 - u) ^ 3 * v ^ 3 * (1 - v) +
    60 * u ^ 3 * (1 - u) ^ 3 * v ^ 4 +
    (3 / 2 : ℝ) * u ^ 4 * (1 - u) ^ 2 * (1 - v) ^ 4 +
    (247 / 8 : ℝ) * u ^ 4 * (1 - u) ^ 2 * v * (1 - v) ^ 3 +
    (1501 / 16 : ℝ) * u ^ 4 * (1 - u) ^ 2 * v ^ 2 * (1 - v) ^ 2 +
    (413 / 4 : ℝ) * u ^ 4 * (1 - u) ^ 2 * v ^ 3 * (1 - v) +
    40 * u ^ 4 * (1 - u) ^ 2 * v ^ 4 +
    u ^ 5 * (1 - u) * (1 - v) ^ 4 +
    (421 / 32 : ℝ) * u ^ 5 * (1 - u) * v * (1 - v) ^ 3 +
    (293 / 8 : ℝ) * u ^ 5 * (1 - u) * v ^ 2 * (1 - v) ^ 2 +
    (153 / 4 : ℝ) * u ^ 5 * (1 - u) * v ^ 3 * (1 - v) +
    14 * u ^ 5 * (1 - u) * v ^ 4 +
    (15 / 64 : ℝ) * u ^ 6 * (1 - v) ^ 4 +
    (73 / 32 : ℝ) * u ^ 6 * v * (1 - v) ^ 3 +
    (93 / 16 : ℝ) * u ^ 6 * v ^ 2 * (1 - v) ^ 2 +
    (23 / 4 : ℝ) * u ^ 6 * v ^ 3 * (1 - v) +
    2 * u ^ 6 * v ^ 4

theorem wrongHalf_oblique_o1_pos_yh_poly_nonnegative
    (u v : ℝ)
    (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1) :
    0 ≤ wrongHalf_oblique_o1_pos_yh_poly u v := by
  have hu01 : 0 ≤ 1 - u := by linarith
  have hv01 : 0 ≤ 1 - v := by linarith
  have hbern : wrongHalf_oblique_o1_pos_yh_poly u v = wrongHalf_oblique_o1_pos_yh_poly_bern u v := by
    dsimp [wrongHalf_oblique_o1_pos_yh_poly, wrongHalf_oblique_o1_pos_yh_poly_bern]
    ring_nf
  rw [hbern]
  dsimp [wrongHalf_oblique_o1_pos_yh_poly_bern]
  positivity

def wrongHalf_oblique_o1_neg_yh_poly (u v : ℝ) : ℝ :=
  (1 / 4 : ℝ) * u ^ 2 +
    (1 / 4 : ℝ) * u ^ 2 * v +
    (-1 / 4 : ℝ) * u ^ 2 * v ^ 2 +
    (1 / 8 : ℝ) * u ^ 3 * v +
    (-1 / 8 : ℝ) * u ^ 3 * v ^ 2 +
    (1 / 8 : ℝ) * u ^ 4 * v ^ 2 +
    (-3 / 16 : ℝ) * u ^ 4 * v ^ 3 +
    (1 / 16 : ℝ) * u ^ 4 * v ^ 4 +
    (1 / 32 : ℝ) * u ^ 5 * v ^ 3 +
    (-1 / 32 : ℝ) * u ^ 5 * v ^ 4 +
    (-1 / 64 : ℝ) * u ^ 6 * v ^ 4

def wrongHalf_oblique_o1_neg_feasible_poly (u v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * 1 +
    (-5 / 4 : ℝ) * u +
    (1 / 4 : ℝ) * u * v +
    (1 / 8 : ℝ) * u ^ 2 +
    (1 / 4 : ℝ) * u ^ 2 * v +
    (1 / 4 : ℝ) * u ^ 2 * v ^ 2 +
    (1 / 16 : ℝ) * u ^ 3 +
    (-5 / 8 : ℝ) * u ^ 3 * v +
    (1 / 16 : ℝ) * u ^ 3 * v ^ 2 +
    (1 / 16 : ℝ) * u ^ 4 +
    (-1 / 16 : ℝ) * u ^ 4 * v +
    (7 / 32 : ℝ) * u ^ 4 * v ^ 2 +
    (1 / 64 : ℝ) * u ^ 5 * v +
    (-5 / 64 : ℝ) * u ^ 5 * v ^ 2 +
    (3 / 128 : ℝ) * u ^ 6 * v ^ 2

def wrongHalf_oblique_o1_neg_yh_poly_bern (u v : ℝ) : ℝ :=
  (1 / 4 : ℝ) * u ^ 2 * (1 - u) ^ 4 * (1 - v) ^ 4 +
    (5 / 4 : ℝ) * u ^ 2 * (1 - u) ^ 4 * v * (1 - v) ^ 3 +
    2 * u ^ 2 * (1 - u) ^ 4 * v ^ 2 * (1 - v) ^ 2 +
    (5 / 4 : ℝ) * u ^ 2 * (1 - u) ^ 4 * v ^ 3 * (1 - v) +
    (1 / 4 : ℝ) * u ^ 2 * (1 - u) ^ 4 * v ^ 4 +
    u ^ 3 * (1 - u) ^ 3 * (1 - v) ^ 4 +
    (41 / 8 : ℝ) * u ^ 3 * (1 - u) ^ 3 * v * (1 - v) ^ 3 +
    (33 / 4 : ℝ) * u ^ 3 * (1 - u) ^ 3 * v ^ 2 * (1 - v) ^ 2 +
    (41 / 8 : ℝ) * u ^ 3 * (1 - u) ^ 3 * v ^ 3 * (1 - v) +
    u ^ 3 * (1 - u) ^ 3 * v ^ 4 +
    (3 / 2 : ℝ) * u ^ 4 * (1 - u) ^ 2 * (1 - v) ^ 4 +
    (63 / 8 : ℝ) * u ^ 4 * (1 - u) ^ 2 * v * (1 - v) ^ 3 +
    (103 / 8 : ℝ) * u ^ 4 * (1 - u) ^ 2 * v ^ 2 * (1 - v) ^ 2 +
    (127 / 16 : ℝ) * u ^ 4 * (1 - u) ^ 2 * v ^ 3 * (1 - v) +
    (3 / 2 : ℝ) * u ^ 4 * (1 - u) ^ 2 * v ^ 4 +
    u ^ 5 * (1 - u) * (1 - v) ^ 4 +
    (43 / 8 : ℝ) * u ^ 5 * (1 - u) * v * (1 - v) ^ 3 +
    9 * u ^ 5 * (1 - u) * v ^ 2 * (1 - v) ^ 2 +
    (177 / 32 : ℝ) * u ^ 5 * (1 - u) * v ^ 3 * (1 - v) +
    u ^ 5 * (1 - u) * v ^ 4 +
    (1 / 4 : ℝ) * u ^ 6 * (1 - v) ^ 4 +
    (11 / 8 : ℝ) * u ^ 6 * v * (1 - v) ^ 3 +
    (19 / 8 : ℝ) * u ^ 6 * v ^ 2 * (1 - v) ^ 2 +
    (47 / 32 : ℝ) * u ^ 6 * v ^ 3 * (1 - v) +
    (15 / 64 : ℝ) * u ^ 6 * v ^ 4

theorem wrongHalf_oblique_o1_neg_yh_poly_nonnegative
    (u v : ℝ)
    (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1) :
    0 ≤ wrongHalf_oblique_o1_neg_yh_poly u v := by
  have hu01 : 0 ≤ 1 - u := by linarith
  have hv01 : 0 ≤ 1 - v := by linarith
  have hbern : wrongHalf_oblique_o1_neg_yh_poly u v = wrongHalf_oblique_o1_neg_yh_poly_bern u v := by
    dsimp [wrongHalf_oblique_o1_neg_yh_poly, wrongHalf_oblique_o1_neg_yh_poly_bern]
    ring_nf
  rw [hbern]
  dsimp [wrongHalf_oblique_o1_neg_yh_poly_bern]
  positivity

theorem wrongHalf_oblique_o1_neg_yh_conditional_nonnegative
    (u v : ℝ)
    (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1)
    (_hfeasible : 0 ≤ wrongHalf_oblique_o1_neg_feasible_poly u v) :
    0 ≤ wrongHalf_oblique_o1_neg_yh_poly u v := by
  exact wrongHalf_oblique_o1_neg_yh_poly_nonnegative u v hu0 hu1 hv0 hv1

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000 in
-- Required for the generated denominator-clearing identity.
/-- Denominator-cleared O1 certificate in the branch `S ≥ 0`, after the
half-angle substitution `p = u/2`, `t = p + (1-p)v`. -/
theorem wrongHalf_oblique_o1_pos_cleared_nonnegative_of_param
    (u v : ℝ)
    (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1) :
    let p : ℝ := u / 2
    let t : ℝ := p + (1 - p) * v
    let dp : ℝ := 1 + p ^ 2
    let dt : ℝ := 1 + t ^ 2
    let a : ℝ := 2 * p / dp
    let c : ℝ := (1 - p ^ 2) / dp
    let r : ℝ := (1 - t ^ 2) / dt
    let s : ℝ := 2 * t / dt
    let R : ℝ := c * r + a * s
    let S : ℝ := c * s - a * r
    let H : ℝ := (1 / 2 : ℝ) * (1 + r + s)
    let sigma0 : ℝ := (1 / 2 : ℝ) * (1 + R + S)
    0 ≤ (H * (sigma0 - a) - r * (c - (1 / 2 : ℝ) * a)) *
      dp * dt ^ 2 := by
  intro p t dp dt a c r s R S H sigma0
  have hcert := wrongHalf_oblique_o1_pos_yh_poly_nonnegative u v hu0 hu1 hv0 hv1
  convert hcert using 1
  · have hdp_ne : 1 + (u / 2) ^ 2 ≠ 0 := by positivity
    have hdt_ne : 1 + (u / 2 + (1 - u / 2) * v) ^ 2 ≠ 0 := by positivity
    dsimp [p, t, dp, dt, a, c, r, s, R, S, H, sigma0,
      wrongHalf_oblique_o1_pos_yh_poly]
    field_simp [hdp_ne, hdt_ne]
    ring_nf

set_option maxRecDepth 7000
set_option maxHeartbeats 4000000 in
-- Required for the generated denominator-clearing identities.
/-- Denominator-cleared O1 certificate in the branch `S ≤ 0`, after the
half-angle substitution `p = u/2`, `t = p v`, assuming the feasible-region
inequality `1 - (a + c/2) sigma0 >= 0`. -/
theorem wrongHalf_oblique_o1_neg_cleared_nonnegative_of_param
    (u v : ℝ)
    (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1) :
    let p : ℝ := u / 2
    let t : ℝ := p * v
    let dp : ℝ := 1 + p ^ 2
    let dt : ℝ := 1 + t ^ 2
    let a : ℝ := 2 * p / dp
    let c : ℝ := (1 - p ^ 2) / dp
    let r : ℝ := (1 - t ^ 2) / dt
    let s : ℝ := 2 * t / dt
    let R : ℝ := c * r + a * s
    let S : ℝ := c * s - a * r
    let H : ℝ := (1 / 2 : ℝ) * (1 + r + s)
    let sigma0 : ℝ := (1 / 2 : ℝ) * (1 + R - S)
    0 ≤ 1 - (a + (1 / 2 : ℝ) * c) * sigma0 →
      0 ≤ (H * (sigma0 - a) - r * (c - (1 / 2 : ℝ) * a)) *
        dp * dt ^ 2 := by
  intro p t dp dt a c r s R S H sigma0 hfeas
  have hcert :=
    wrongHalf_oblique_o1_neg_yh_poly_nonnegative u v hu0 hu1 hv0 hv1
  convert hcert using 1
  · have hdp_ne : 1 + (u / 2) ^ 2 ≠ 0 := by positivity
    have hdt_ne : 1 + (u / 2 * v) ^ 2 ≠ 0 := by positivity
    dsimp [p, t, dp, dt, a, c, r, s, R, S, H, sigma0,
      wrongHalf_oblique_o1_neg_yh_poly]
    field_simp [hdp_ne, hdt_ne]
    ring_nf

set_option maxRecDepth 7000
set_option maxHeartbeats 5000000 in
-- Required for the generated denominator-clearing identity.
/-- Denominator-cleared O2 discriminant certificate after the half-angle
substitution `p = u/2`, `t = p + (1-p)v`. -/
theorem wrongHalf_oblique_o2_cleared_nonnegative_of_param
    (u v : ℝ)
    (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1) :
    let p : ℝ := u / 2
    let t : ℝ := p + (1 - p) * v
    let dp : ℝ := 1 + p ^ 2
    let dt : ℝ := 1 + t ^ 2
    let a : ℝ := 2 * p / dp
    let c : ℝ := (1 - p ^ 2) / dp
    let r : ℝ := (1 - t ^ 2) / dt
    let s : ℝ := 2 * t / dt
    let R : ℝ := c * r + a * s
    let S : ℝ := c * s - a * r
    let H : ℝ := (1 / 2 : ℝ) * (1 + r + s)
    let h : ℝ := (1 / 2 : ℝ) * (1 + a + c)
    let sigma0 : ℝ := (1 / 2 : ℝ) * (1 + R + S)
    0 ≤ (4 * R * S * (h * sigma0 - 1) - (H - h * R - S * sigma0) ^ 2) *
      dp ^ 4 * dt ^ 4 := by
  intro p t dp dt a c r s R S H h sigma0
  have hcert := wrongHalf_oblique_o2_discriminant_poly_nonnegative u v hu0 hu1 hv0 hv1
  convert hcert using 1
  · have hdp_ne : 1 + (u / 2) ^ 2 ≠ 0 := by positivity
    have hdt_ne : 1 + (u / 2 + (1 - u / 2) * v) ^ 2 ≠ 0 := by positivity
    dsimp [p, t, dp, dt, a, c, r, s, R, S, H, h, sigma0,
      wrongHalf_oblique_o2_discriminant_poly]
    field_simp [hdp_ne, hdt_ne]
    ring_nf

set_option maxRecDepth 7000
set_option maxHeartbeats 4000000 in
/-- O1 certificate after the half-angle substitution on the positive-`S`
branch, with denominators divided out. -/
theorem wrongHalf_oblique_o1_pos_nonnegative_of_param
    (u v : ℝ)
    (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1) :
    let p : ℝ := u / 2
    let t : ℝ := p + (1 - p) * v
    let dp : ℝ := 1 + p ^ 2
    let dt : ℝ := 1 + t ^ 2
    let a : ℝ := 2 * p / dp
    let c : ℝ := (1 - p ^ 2) / dp
    let r : ℝ := (1 - t ^ 2) / dt
    let s : ℝ := 2 * t / dt
    let R : ℝ := c * r + a * s
    let S : ℝ := c * s - a * r
    let H : ℝ := (1 / 2 : ℝ) * (1 + r + s)
    let sigma0 : ℝ := (1 / 2 : ℝ) * (1 + R + S)
    0 ≤ H * (sigma0 - a) - r * (c - (1 / 2 : ℝ) * a) := by
  intro p t dp dt a c r s R S H sigma0
  have hdp_pos : 0 < dp := by dsimp [dp, p]; positivity
  have hdt_pos : 0 < dt := by dsimp [dt, t, p]; positivity
  have hfactor_pos : 0 < dp * dt ^ 2 :=
    mul_pos hdp_pos (pow_pos hdt_pos 2)
  have hcleared :=
    wrongHalf_oblique_o1_pos_cleared_nonnegative_of_param u v hu0 hu1 hv0 hv1
  change 0 ≤
    (H * (sigma0 - a) - r * (c - (1 / 2 : ℝ) * a)) *
      dp * dt ^ 2 at hcleared
  rw [mul_assoc] at hcleared
  exact nonneg_of_mul_nonneg_left hcleared hfactor_pos

set_option maxRecDepth 7000
set_option maxHeartbeats 4000000 in
/-- O1 certificate after the half-angle substitution on the negative-`S`
branch, with denominators divided out. -/
theorem wrongHalf_oblique_o1_neg_nonnegative_of_param
    (u v : ℝ)
    (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1) :
    let p : ℝ := u / 2
    let t : ℝ := p * v
    let dp : ℝ := 1 + p ^ 2
    let dt : ℝ := 1 + t ^ 2
    let a : ℝ := 2 * p / dp
    let c : ℝ := (1 - p ^ 2) / dp
    let r : ℝ := (1 - t ^ 2) / dt
    let s : ℝ := 2 * t / dt
    let R : ℝ := c * r + a * s
    let S : ℝ := c * s - a * r
    let H : ℝ := (1 / 2 : ℝ) * (1 + r + s)
    let sigma0 : ℝ := (1 / 2 : ℝ) * (1 + R - S)
    0 ≤ 1 - (a + (1 / 2 : ℝ) * c) * sigma0 →
      0 ≤ H * (sigma0 - a) - r * (c - (1 / 2 : ℝ) * a) := by
  intro p t dp dt a c r s R S H sigma0 hfeas
  have hdp_pos : 0 < dp := by dsimp [dp, p]; positivity
  have hdt_pos : 0 < dt := by dsimp [dt, t, p]; positivity
  have hfactor_pos : 0 < dp * dt ^ 2 :=
    mul_pos hdp_pos (pow_pos hdt_pos 2)
  have hcleared :=
    wrongHalf_oblique_o1_neg_cleared_nonnegative_of_param u v hu0 hu1 hv0 hv1
  change
    0 ≤ 1 - (a + (1 / 2 : ℝ) * c) * sigma0 →
      0 ≤ (H * (sigma0 - a) - r * (c - (1 / 2 : ℝ) * a)) *
        dp * dt ^ 2 at hcleared
  have hprod := hcleared hfeas
  rw [mul_assoc] at hprod
  exact nonneg_of_mul_nonneg_left hprod hfactor_pos

set_option maxRecDepth 7000
set_option maxHeartbeats 4000000 in
/-- O2 discriminant certificate after the half-angle substitution, with
denominators divided out. -/
theorem wrongHalf_oblique_o2_nonnegative_of_param
    (u v : ℝ)
    (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1) :
    let p : ℝ := u / 2
    let t : ℝ := p + (1 - p) * v
    let dp : ℝ := 1 + p ^ 2
    let dt : ℝ := 1 + t ^ 2
    let a : ℝ := 2 * p / dp
    let c : ℝ := (1 - p ^ 2) / dp
    let r : ℝ := (1 - t ^ 2) / dt
    let s : ℝ := 2 * t / dt
    let R : ℝ := c * r + a * s
    let S : ℝ := c * s - a * r
    let H : ℝ := (1 / 2 : ℝ) * (1 + r + s)
    let h : ℝ := (1 / 2 : ℝ) * (1 + a + c)
    let sigma0 : ℝ := (1 / 2 : ℝ) * (1 + R + S)
    0 ≤ 4 * R * S * (h * sigma0 - 1) - (H - h * R - S * sigma0) ^ 2 := by
  intro p t dp dt a c r s R S H h sigma0
  have hdp_pos : 0 < dp := by dsimp [dp, p]; positivity
  have hdt_pos : 0 < dt := by dsimp [dt, t, p]; positivity
  have hfactor_pos : 0 < dp ^ 4 * dt ^ 4 :=
    mul_pos (pow_pos hdp_pos 4) (pow_pos hdt_pos 4)
  have hcleared :=
    wrongHalf_oblique_o2_cleared_nonnegative_of_param u v hu0 hu1 hv0 hv1
  change 0 ≤
    (4 * R * S * (h * sigma0 - 1) - (H - h * R - S * sigma0) ^ 2) *
      dp ^ 4 * dt ^ 4 at hcleared
  rw [mul_assoc] at hcleared
  exact nonneg_of_mul_nonneg_left hcleared hfactor_pos

end CenterAreaLemma
