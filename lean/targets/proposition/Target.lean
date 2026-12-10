import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.SetTheory.Cardinal.Finite

open PowerSeries
open scoped BigOperators

/-- Check the inequality on each complete consecutive pair. -/
def HopkinsMunagiAffineArndt.Paired (s t : ℕ) (k : ℤ) : List ℕ → Prop
  | a :: b :: rest =>
      (t : ℤ) * b + k < (s : ℤ) * a ∧ HopkinsMunagiAffineArndt.Paired s t k rest
  | _ => True

noncomputable def HopkinsMunagiAffineArndt.count (s t : ℕ) (k : ℤ) (n : ℕ) : ℕ :=
  Nat.card {c : Composition n // HopkinsMunagiAffineArndt.Paired s t k c.blocks}

private def HopkinsMunagiAffineArndt.cutoff (s t : ℕ) (k : ℤ) : ℕ :=
  (((s : ℤ) - k - 1) / t).toNat

private noncomputable def HopkinsMunagiAffineArndt.initialPolynomial (B : ℕ) :
    PowerSeries ℤ :=
  ∑ j ∈ Finset.range (B + 1), X ^ (j + 1)

private def HopkinsMunagiAffineArndt.progressionExponent (s t : ℕ) (k : ℤ) (r : ℕ) :
    ℕ :=
  let b := HopkinsMunagiAffineArndt.cutoff s t k + r
  ((b : ℤ) + ((t : ℤ) * b + k) / s + 1).toNat

noncomputable def HopkinsMunagiAffineArndt.denominator (s t : ℕ) (k : ℤ) :
    PowerSeries ℤ :=
  let B := HopkinsMunagiAffineArndt.cutoff s t k
  (1 - X ^ (s + t)) * (1 - HopkinsMunagiAffineArndt.initialPolynomial B) -
    ∑ i ∈ Finset.range s, X ^ HopkinsMunagiAffineArndt.progressionExponent s t k (i + 1)

/-- Uniform enumeration for the affine scaled Arndt question in §3. -/
def wishpool_target_prop : Prop :=
  ∀ (s t : ℕ) (k : ℤ) (n : ℕ), 0 < s → 0 < t → Nat.Coprime s t →
    (HopkinsMunagiAffineArndt.count s t k n : ℤ) =
      coeff n
        ((1 - X ^ (s + t)) * invOfUnit (HopkinsMunagiAffineArndt.denominator s t k) 1)
