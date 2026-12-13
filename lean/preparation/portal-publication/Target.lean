import Mathlib

open PowerSeries

abbrev HeRiordanSymbols (ℓ : ℕ) := PowerSeries ℂ × (Fin ℓ → PowerSeries ℂ)

def heRiordanValid {ℓ : ℕ} (D : HeRiordanSymbols ℓ) : Prop :=
  D.1.constantCoeff = 0 ∧ D.1.coeff 1 ≠ 0 ∧ ∀ r, (D.2 r).constantCoeff ≠ 0

noncomputable def heRiordanSubstitute (F H : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n =>
    (Finset.range (n + 1)).sum fun j => H.coeff j * (F ^ j).coeff n

noncomputable def heRiordanMul {ℓ : ℕ} (D E : HeRiordanSymbols ℓ) :
    HeRiordanSymbols ℓ :=
  (heRiordanSubstitute D.1 E.1, fun r => D.2 r * heRiordanSubstitute D.1 (E.2 r))

noncomputable def heRiordanOne (ℓ : ℕ) : HeRiordanSymbols ℓ :=
  (X, fun _ => 1)

noncomputable def heRiordanPow {ℓ : ℕ} (D : HeRiordanSymbols ℓ) :
    ℕ → HeRiordanSymbols ℓ
  | 0 => heRiordanOne ℓ
  | n + 1 => heRiordanMul (heRiordanPow D n) D

def heRiordanFiniteOrder {ℓ : ℕ} (D : HeRiordanSymbols ℓ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ heRiordanPow D n = heRiordanOne ℓ

def heRiordanConjugate {ℓ : ℕ} (D E : HeRiordanSymbols ℓ) : Prop :=
  ∃ C : HeRiordanSymbols ℓ, heRiordanValid C ∧
    heRiordanMul C D = heRiordanMul E C

def heRiordanCompression {ℓ : ℕ} (D : HeRiordanSymbols ℓ) (r : Fin ℓ) :
    HeRiordanSymbols 1 :=
  (D.1, fun _ => D.2 r)

/-- A family of finite-order residue-block classes occurs in one finite-order array
if and only if their substitution series have a common linear coefficient. -/
def wishpool_target_prop : Prop :=
  ∀ ℓ : ℕ, 2 ≤ ℓ →
    ∀ B : Fin ℓ → HeRiordanSymbols 1,
      (∀ r, heRiordanValid (B r)) →
      (∀ r, heRiordanFiniteOrder (B r)) →
      ((∃ D : HeRiordanSymbols ℓ, heRiordanValid D ∧ heRiordanFiniteOrder D ∧
          ∀ r, heRiordanConjugate (heRiordanCompression D r) (B r)) ↔
        ∃ ω : ℂ, ∀ r, (B r).1.coeff 1 = ω)
