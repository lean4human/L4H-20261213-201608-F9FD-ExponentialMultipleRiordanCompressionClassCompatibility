-- trureturing-ref: 3b461d0bd2ce2178c3804e4a5ae7a24deeaac162
import Target
import D5.S3.Combinatorics.Riordan.Exponential.HeQuestionSixTwo

open PowerSeries RiordanInterleave
open RiordanAverage (Coordinates)

private theorem subst_eq_truncated (F H : PowerSeries ℂ) (hF : F.constantCoeff = 0) :
    H.subst F = heRiordanSubstitute F H := by
  ext n
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hF), heRiordanSubstitute, coeff_mk]
  simp only [smul_eq_mul]
  classical
  apply finsum_eq_finsetSum_of_support_subset
  intro j hj
  by_contra h
  have hnj : n < j := by simpa [Finset.mem_range, Nat.lt_succ_iff, not_le] using h
  have hzero : (F ^ j).coeff n = 0 :=
    coeff_of_lt_order n ((show (n : ℕ∞) < j by exact_mod_cast hnj).trans_le
      (le_order_pow_of_constantCoeff_eq_zero j hF))
  exact hj (by simp [hzero])

private def coordinatesToSymbols {ℓ : ℕ} (x : Coordinates ℓ) : HeRiordanSymbols ℓ :=
  (x.substitution, x.multiplier)

private def symbolsToCoordinates {ℓ : ℕ} (D : HeRiordanSymbols ℓ) (h : heRiordanValid D) :
    Coordinates ℓ :=
  ⟨D.1, D.2, h.1, h.2.1, h.2.2⟩

private theorem symbolsValid {ℓ : ℕ} (x : Coordinates ℓ) :
    heRiordanValid (coordinatesToSymbols x) :=
  ⟨x.substitution_zero, x.substitution_linear, x.multiplier_unit⟩

private theorem symbolsInjective {ℓ : ℕ} :
    Function.Injective (coordinatesToSymbols : Coordinates ℓ → HeRiordanSymbols ℓ) :=
  fun _ _ h => Coordinates.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

private theorem symbolsOne {ℓ : ℕ} :
    coordinatesToSymbols (1 : Coordinates ℓ) = heRiordanOne ℓ := rfl

private theorem symbolsMul {ℓ : ℕ} (x y : Coordinates ℓ) :
    coordinatesToSymbols (x * y) =
      heRiordanMul (coordinatesToSymbols x) (coordinatesToSymbols y) := by
  refine Prod.ext ?_ (funext fun r => ?_)
  · exact subst_eq_truncated x.substitution y.substitution x.substitution_zero
  · exact congrArg (x.multiplier r * ·)
      (subst_eq_truncated x.substitution (y.multiplier r) x.substitution_zero)

private theorem symbolsPow {ℓ : ℕ} (x : Coordinates ℓ) (n : ℕ) :
    coordinatesToSymbols (x ^ n) = heRiordanPow (coordinatesToSymbols x) n := by
  induction n with
  | zero => rw [pow_zero, heRiordanPow, symbolsOne]
  | succ n ih => rw [pow_succ, heRiordanPow, symbolsMul, ih]

private theorem symbolsFiniteOrder {ℓ : ℕ} (x : Coordinates ℓ) :
    heRiordanFiniteOrder (coordinatesToSymbols x) ↔ IsOfFinOrder x := by
  rw [isOfFinOrder_iff_pow_eq_one, heRiordanFiniteOrder]
  simp only [← symbolsPow, ← symbolsOne, symbolsInjective.eq_iff]

private theorem symbolsConjugate {ℓ : ℕ} (x y : Coordinates ℓ) :
    heRiordanConjugate (coordinatesToSymbols x) (coordinatesToSymbols y) ↔ IsConj x y := by
  rw [isConj_iff]
  constructor
  · rintro ⟨D, hD, h⟩
    let c := symbolsToCoordinates D hD
    have h' : heRiordanMul (coordinatesToSymbols c) (coordinatesToSymbols x) =
        heRiordanMul (coordinatesToSymbols y) (coordinatesToSymbols c) := h
    have hc : c * x = y * c := symbolsInjective (by simpa only [symbolsMul] using h')
    exact ⟨c, by rw [hc, mul_inv_cancel_right]⟩
  · rintro ⟨c, hc⟩
    have h : c * x = y * c := by rw [← hc, inv_mul_cancel_right]
    exact ⟨coordinatesToSymbols c, symbolsValid c, by
      rw [← symbolsMul, ← symbolsMul, h]⟩

private theorem finOrderThroughEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (x : G) : IsOfFinOrder (e x) ↔ IsOfFinOrder x := by
  exact Function.Injective.isOfFinOrder_iff (f := e.toMonoidHom) e.injective

private theorem isConjThroughEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (x y : G) : IsConj x y ↔ IsConj (e x) (e y) := by
  constructor
  · exact e.toMonoidHom.map_isConj
  · intro h
    have h' := e.symm.toMonoidHom.map_isConj h
    change IsConj (e.symm (e x)) (e.symm (e y)) at h'
    simpa only [e.symm_apply_apply] using h'

private def compressCoordinates {ℓ : ℕ} (x : Coordinates ℓ) (r : Fin ℓ) : Coordinates 1 :=
  ⟨x.substitution, fun _ => x.multiplier r, x.substitution_zero,
    x.substitution_linear, fun _ => x.multiplier_unit r⟩

/-- The entries of residue `r` use the weight `weight r n = (ℓ * n + r)!`. -/
private noncomputable def weightedBlockEntries {ℓ : ℕ} (r : Fin ℓ) (x : Coordinates 1) :
    Raw ℂ :=
  RiordanWeighted.entry (weight r) (x.multiplier 0) x.substitution

private theorem weightedBlockEntriesInjective {ℓ : ℕ} (r : Fin ℓ) :
    Function.Injective (weightedBlockEntries r) := by
  intro x y h
  have hxy := RiordanWeighted.entry_injective (weight r) (weight_ne_zero r)
    (PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr (x.multiplier_unit 0))) h
  apply Coordinates.ext hxy.2
  funext i
  rw [Subsingleton.elim i 0]
  exact hxy.1

private noncomputable def weightedBlockEquiv {ℓ : ℕ} (r : Fin ℓ) :
    Coordinates 1 ≃ RiordanPaper.Compression r :=
  Equiv.ofInjective (weightedBlockEntries r) (weightedBlockEntriesInjective r)

/-- The group structure on `Compression r` is transported along this weighted encoding. -/
private noncomputable def weightedCompressionEquiv {ℓ : ℕ} (r : Fin ℓ) :
    Coordinates 1 ≃* RiordanPaper.Compression r :=
  { weightedBlockEquiv r with
    map_mul' x y := by
      change weightedBlockEquiv r (x * y) =
        weightedBlockEquiv r ((weightedBlockEquiv r).symm (weightedBlockEquiv r x) *
          (weightedBlockEquiv r).symm (weightedBlockEquiv r y))
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] }

private theorem compressionOfCoordinates {ℓ : ℕ} [NeZero ℓ]
    (x : Coordinates ℓ) (r : Fin ℓ) :
    RiordanPaper.compression r (ExponentialRaw.coordinatesEquiv x) =
      weightedCompressionEquiv r (compressCoordinates x r) := by
  change weightedCompressionEquiv r
    (compressCoordinates (ExponentialRaw.coordinatesEquiv.symm
      (ExponentialRaw.coordinatesEquiv x)) r) = _
  rw [MulEquiv.symm_apply_apply]

private theorem compressionLinear {ℓ : ℕ} (r : Fin ℓ) (x : Coordinates 1) :
    (↑(RiordanPaper.compressionParameters r (weightedCompressionEquiv r x) 0) : ℂ) =
      x.substitution.coeff 1 := by
  change (↑(Coordinates.parameters
    ((weightedCompressionEquiv r).symm (weightedCompressionEquiv r x)) 0) : ℂ) = _
  simp only [MulEquiv.symm_apply_apply, Coordinates.parameters_zero] <;> rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro ℓ hℓ B hValid hFinite
  let : NeZero ℓ := ⟨by omega⟩
  let e : Coordinates ℓ ≃* ExponentialRaw ℓ := ExponentialRaw.coordinatesEquiv
  let blocks (r : Fin ℓ) : Coordinates 1 := symbolsToCoordinates (B r) (hValid r)
  let matrices (r : Fin ℓ) : RiordanPaper.Compression r :=
    weightedCompressionEquiv r (blocks r)
  have matrixFinite (r : Fin ℓ) : IsOfFinOrder (matrices r) :=
    (finOrderThroughEquiv (weightedCompressionEquiv r) (blocks r)).mpr
      ((symbolsFiniteOrder (blocks r)).mp (hFinite r))
  have criterion := (RiordanPaper.question6_2.{0} (ℓ := ℓ)).2.2.2.1 matrices matrixFinite
  have slope (r : Fin ℓ) :
      (↑(RiordanPaper.compressionParameters r (matrices r) 0) : ℂ) =
        (B r).1.coeff 1 :=
    compressionLinear r (blocks r)
  have conjugacy (x : Coordinates ℓ) (r : Fin ℓ) :
      heRiordanConjugate (heRiordanCompression (coordinatesToSymbols x) r) (B r) ↔
        IsConj (RiordanPaper.compression r (e x)) (matrices r) := by
    change heRiordanConjugate (coordinatesToSymbols (compressCoordinates x r))
      (coordinatesToSymbols (blocks r)) ↔
      IsConj (RiordanPaper.compression r (ExponentialRaw.coordinatesEquiv x))
        (weightedCompressionEquiv r (blocks r))
    rw [compressionOfCoordinates, symbolsConjugate]
    exact isConjThroughEquiv (weightedCompressionEquiv r) (compressCoordinates x r) (blocks r)
  constructor
  · rintro ⟨D, hD, hFin, hConj⟩
    let x := symbolsToCoordinates D hD
    have hFinRaw := (finOrderThroughEquiv e x).mpr ((symbolsFiniteOrder x).mp hFin)
    obtain ⟨ω, hω⟩ := criterion.mp ⟨e x, hFinRaw, fun r => (conjugacy x r).mp (hConj r)⟩
    exact ⟨(ω : ℂ), fun r =>
      (slope r).symm.trans (congrArg (fun u : ℂˣ => (u : ℂ)) (hω r))⟩
  · rintro ⟨ω, hω⟩
    let r₀ : Fin ℓ := ⟨0, by omega⟩
    have hωne : ω ≠ 0 := by
      rw [← hω r₀]
      exact (hValid r₀).2.1
    let ωunit : ℂˣ := Units.mk0 ω hωne
    have hUnits (r : Fin ℓ) : RiordanPaper.compressionParameters r (matrices r) 0 = ωunit := by
      apply Units.ext
      exact (slope r).trans (hω r)
    obtain ⟨A, hA, hConj⟩ := criterion.mpr ⟨ωunit, hUnits⟩
    let x := e.symm A
    have hx : e x = A := e.apply_symm_apply A
    refine ⟨coordinatesToSymbols x, symbolsValid x, ?_, ?_⟩
    · apply (symbolsFiniteOrder x).mpr
      apply (finOrderThroughEquiv e x).mp
      rw [hx]
      exact hA
    · intro r
      apply (conjugacy x r).mpr
      rw [hx]
      exact hConj r
