import SqueezeBench.Problems.Golomb.Records.Upper.V014.Def
import SqueezeBench.Problems.Golomb.Records.Upper.V013.Proof

namespace SqueezeBench.Golomb.Upper.V014

private theorem f101 : f 101 ≤ 8897 :=
  V007.f_le_of_rulerCheck
    [0, 36, 156, 158, 319, 434, 611, 803, 829, 904, 921, 946, 1054, 1168, 1209, 1437, 1484,
      1588, 1690, 1754, 1929, 2050, 2083, 2166, 2350, 2522, 2532, 2656, 2674, 2726, 2865,
      2904, 3011, 3078, 3227, 3305, 3389, 3392, 3465, 3469, 3766, 3857, 3892, 3906, 4001,
      4316, 4321, 4570, 4578, 4589, 4663, 4799, 4844, 5014, 5207, 5247, 5279, 5295, 5301,
      5414, 5551, 5604, 5633, 5654, 5830, 6003, 6071, 6201, 6370, 6435, 6647, 6678, 6706,
      6775, 7120, 7177, 7273, 7288, 7300, 7334, 7400, 7505, 7586, 7595, 7646, 7684, 7794,
      7831, 8014, 8305, 8335, 8464, 8595, 8653, 8666, 8791, 8798, 8853, 8854, 8877, 8897]
    101 8897 rfl (by decide +kernel)

theorem valid : SqueezeBench.UpperBoundHolds SqueezeBench.Golomb.f record :=
  SqueezeBench.patch_valid' SqueezeBench.Golomb.Upper.V013.valid f101

theorem improves : SqueezeBench.ImprovesUpper SqueezeBench.Golomb.Upper.V013.record record :=
  SqueezeBench.patch_improves' (by decide +kernel)

theorem strict :
    SqueezeBench.StrictlyImprovesUpper SqueezeBench.Golomb.nMin SqueezeBench.Golomb.Upper.V013.record record :=
  SqueezeBench.patch_strict' (by decide) (by decide +kernel)

end SqueezeBench.Golomb.Upper.V014
