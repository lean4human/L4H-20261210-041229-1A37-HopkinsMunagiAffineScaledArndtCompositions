-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.Combinatorics.Compositions.AffineScaledArndt

open D5.S3.Combinatorics.Compositions.AffineScaledArndt

private theorem target_paired_iff (s t : ℕ) (k : ℤ) :
    ∀ xs : List ℕ, HopkinsMunagiAffineArndt.Paired s t k xs ↔ Paired s t k xs
  | [] => by simp only [HopkinsMunagiAffineArndt.Paired, Paired]
  | [_] => by simp only [HopkinsMunagiAffineArndt.Paired, Paired]
  | a :: b :: rest => by
      simp only [HopkinsMunagiAffineArndt.Paired, Paired, target_paired_iff s t k rest]

theorem wishpool_solution : wishpool_target_prop := by
  intro s t k n hs ht _hcoprime
  have hcount : HopkinsMunagiAffineArndt.count s t k n = count s t k n := by
    have hpaired : HopkinsMunagiAffineArndt.Paired s t k = Paired s t k :=
      funext fun xs => propext (target_paired_iff s t k xs)
    unfold HopkinsMunagiAffineArndt.count count
    rw [hpaired]
    exact @Nat.card_eq_fintype_card _ _
  have hdenominator :
      HopkinsMunagiAffineArndt.denominator s t k = denominator s t k := by
    with_unfolding_all rfl
  rw [hcount, hdenominator]
  exact count_eq_coefficient (k := k) hs ht n
