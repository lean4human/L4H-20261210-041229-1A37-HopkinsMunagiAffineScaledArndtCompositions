-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.Combinatorics.Compositions.AffineScaledArndt

open D5.S3.Combinatorics.Compositions.AffineScaledArndt in
theorem wishpool_solution : wishpool_target_prop := by
  intro s t k n hs ht _hcoprime
  change (Nat.card (Affine s t k n) : ℤ) =
    PowerSeries.coeff n
      ((1 - PowerSeries.X ^ (s + t)) * PowerSeries.invOfUnit (denominator s t k) 1)
  simpa only [count, ← Nat.card_eq_fintype_card] using count_eq_coefficient hs ht n
