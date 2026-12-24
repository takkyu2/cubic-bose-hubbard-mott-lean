module

public import BH.Model

/-!
# Occupation basis, canonical spectrum and exact response identities
-/

@[expose] public section
noncomputable section

/-!
## The full symmetric sector and its normalized hopping amplitudes
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

@[simp] theorem card_site (L : ℕ) :
    Fintype.card (Site L) = (L + 3)^3 := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

theorem volume_eq (L : ℕ) : volume L = (L + 3 : ℝ)^3 := by
  simp [volume]

theorem volume_pos (L : ℕ) : 0 < volume L := by
  rw [volume_eq]
  positivity

theorem rho_pos (L : ℕ) (hN : 0 < N) : 0 < rho L N :=
  div_pos (by positivity) (volume_pos L)

theorem card_fock (L N : ℕ) :
    Fintype.card (Fock L N) = ((L + 3)^3 + N - 1).choose N := by
  rw [Sym.card_sym_eq_choose, card_site]

theorem pack_surjective (L N : ℕ) : Function.Surjective (@pack L N) := by
  intro m
  let v : List.Vector (Site L) N := ⟨m.1.toList, by simp⟩
  refine ⟨v.get, ?_⟩
  rw [pack, List.Vector.ofFn_get]
  exact Sym.ext (Multiset.coe_toList _)

theorem occ_pack (X : Labels L N) (x : Site L) :
    occ (pack X) x = #{i | X i = x} := by
  change Multiset.count x (↑(List.Vector.ofFn X).toList : Multiset (Site L)) = _
  rw [List.Vector.toList_ofFn, Multiset.coe_count, List.count_ofFn]

theorem all_on_one_site (N : ℕ) (x : Site L) : ∃ m : Fock L N, occ m x = N := by
  refine ⟨pack (fun _ => x), ?_⟩
  simp [occ_pack]

theorem pack_perm (X : Labels L N) (σ : Equiv.Perm (Fin N)) :
    pack (X ∘ σ) = pack X := by
  apply Sym.ext
  change (↑(List.Vector.ofFn (X ∘ σ)).toList : Multiset (Site L)) =
    ↑(List.Vector.ofFn X).toList
  rw [List.Vector.toList_ofFn, List.Vector.toList_ofFn]
  exact Quot.sound (σ.ofFn_comp_perm X)

theorem pack_eq_iff (X Y : Labels L N) :
    pack X = pack Y ↔ ∃ σ : Equiv.Perm (Fin N), Y = X ∘ σ := by
  constructor
  · intro h
    have hc (x : Site L) : Fintype.card {i // Y i = x} = Fintype.card {i // X i = x} := by
      rw [Fintype.card_subtype, Fintype.card_subtype, ← occ_pack, ← occ_pack, h]
    let e := fun x => Fintype.equivOfCardEq (hc x)
    exact ⟨Equiv.ofFiberEquiv e, funext fun i => (Equiv.ofFiberEquiv_map e i).symm⟩
  · rintro ⟨σ, rfl⟩
    exact (pack_perm X σ).symm

theorem copies_pos (m : Fock L N) : 0 < copies m := by
  obtain ⟨X, hX⟩ := pack_surjective L N m
  unfold copies
  exact_mod_cast (Fintype.card_pos_iff.mpr ⟨⟨X, hX⟩⟩ :
    0 < Fintype.card {Y : Labels L N // pack Y = m})

theorem B_mulVec (v : Fock L N → ℝ) (X : Labels L N) :
    (B L N *ᵥ v) X = v (pack X) / Real.sqrt (copies (pack X)) := by
  simp [Matrix.mulVec, dotProduct, B, div_eq_mul_inv, mul_comm]

theorem B_isometry (L N : ℕ) : (B L N)ᵀ * B L N = 1 := by
  ext m n
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases h : m = n
  · subst n
    have hm := copies_pos m
    simp only [B, transpose_apply, of_apply, ite_mul, zero_mul, mul_ite, mul_zero, ite_true, ← Finset.sum_filter, sum_const, nsmul_eq_mul, filter_filter, and_self]
    rw [← Fintype.card_subtype]
    change copies m * ((Real.sqrt (copies m))⁻¹ * (Real.sqrt (copies m))⁻¹) = 1
    rw [← mul_inv, Real.mul_self_sqrt hm.le, mul_inv_cancel₀ hm.ne']
  · rw [ite_eq_right h]
    refine sum_eq_zero fun X _ => ?_
    simp only [B, transpose_apply, of_apply]
    by_cases hX : pack X = m
    · rw [ite_eq_right (hX ▸ h : pack X ≠ n), mul_zero]
    · rw [ite_eq_right hX, zero_mul]

theorem B_image_iff (f : Labels L N → ℝ) :
    (∃ v, B L N *ᵥ v = f) ↔ ∀ σ : Equiv.Perm (Fin N), ∀ X, f (X ∘ σ) = f X := by
  constructor
  · rintro ⟨v, rfl⟩ σ X
    rw [B_mulVec, B_mulVec, pack_perm]
  · intro hs
    choose r hr using pack_surjective L N
    refine ⟨fun m => f (r m) * Real.sqrt (copies m), ?_⟩
    funext X
    obtain ⟨σ, hσ⟩ := (pack_eq_iff X (r (pack X))).mp (hr _).symm
    rw [B_mulVec, mul_div_cancel_right₀ _ (Real.sqrt_pos_of_pos (copies_pos _)).ne',
      hσ, hs]

theorem B_pair (v w : Fock L N → ℝ) :
    (B L N *ᵥ v) ⬝ᵥ (B L N *ᵥ w) = v ⬝ᵥ w := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, B_isometry,
    one_mulVec, dotProduct_comm]

theorem projection_fixes {f : Labels L N → ℝ}
    (hf : ∀ σ : Equiv.Perm (Fin N), ∀ X, f (X ∘ σ) = f X) :
    B L N *ᵥ (B L N)ᵀ *ᵥ f = f := by
  obtain ⟨v, rfl⟩ := (B_image_iff f).mpr hf
  rw [mulVec_mulVec v, B_isometry, one_mulVec]

/-- One-particle matrix units before restricting to symmetric tensors. -/
def rawHop (N : ℕ) (x y : Site L) : Matrix (Labels L N) (Labels L N) ℝ :=
  ∑ i : Fin N, Matrix.of fun X Y : Labels L N =>
    if X i = x ∧ Function.update X i y = Y then (1 : ℝ) else 0

theorem rawHop_mulVec (x y : Site L) (f : Labels L N → ℝ) (X : Labels L N) :
    (rawHop N x y *ᵥ f) X = ∑ i, if X i = x then f (Function.update X i y) else 0 := by
  simp only [rawHop, Matrix.mulVec, dotProduct, Matrix.sum_apply, of_apply, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases h : X i = x <;> simp [h, ite_mul]

theorem rawHop_transpose (N : ℕ) (x y : Site L) :
    (rawHop N x y)ᵀ = rawHop N y x := by
  ext X Y
  simp only [transpose_apply, rawHop, Matrix.sum_apply, of_apply]
  refine sum_congr rfl fun i _ => ?_
  have : (Y i = x ∧ Function.update Y i y = X) ↔
      (X i = y ∧ Function.update X i x = Y) := by
    constructor
    · rintro ⟨h, rfl⟩
      simp [← h]
    · rintro ⟨h, rfl⟩
      simp [← h]
  simp only [this]

theorem hop_eq (N : ℕ) (x y : Site L) :
    hop N x y = (B L N)ᵀ * rawHop N x y * B L N := rfl

theorem hop_transpose (N : ℕ) (x y : Site L) :
    (hop N x y)ᵀ = hop N y x := by
  rw [hop_eq, transpose_mul, transpose_mul, transpose_transpose, rawHop_transpose,
    ← Matrix.mul_assoc, ← hop_eq]

theorem rawHop_perm (x y : Site L) (v : Fock L N → ℝ) (σ : Equiv.Perm (Fin N))
    (X : Labels L N) :
    (rawHop N x y *ᵥ B L N *ᵥ v) (X ∘ σ) = (rawHop N x y *ᵥ B L N *ᵥ v) X := by
  rw [rawHop_mulVec, rawHop_mulVec]
  refine Fintype.sum_equiv σ _ _ fun i => ?_
  have hu : Function.update (X ∘ σ) i y = Function.update X (σ i) y ∘ σ := by
    funext k
    simp [Function.update_apply]
  rw [hu, B_mulVec, B_mulVec, pack_perm]
  rfl

theorem B_hop (x y : Site L) (v : Fock L N → ℝ) :
    B L N *ᵥ hop N x y *ᵥ v = rawHop N x y *ᵥ B L N *ᵥ v := by
  rw [hop_eq, ← mulVec_mulVec, ← mulVec_mulVec]
  exact projection_fixes (rawHop_perm x y v)

theorem B_injective (L N : ℕ) : Function.Injective (B L N).mulVec := by
  intro v w hv
  have hw := congrArg (B L N)ᵀ.mulVec hv
  simpa only [mulVec_mulVec, B_isometry, one_mulVec] using hw

theorem occupation_sum (m : Fock L N) : (∑ x, occ m x) = N := by
  obtain ⟨X, rfl⟩ := pack_surjective L N m
  simp only [occ_pack, card_filter]
  rw [sum_comm]
  simp

theorem B_diag (u : Fock L N → ℝ) (v : Fock L N → ℝ) (X : Labels L N) :
    (B L N *ᵥ diagonal u *ᵥ v) X = u (pack X) * (B L N *ᵥ v) X := by
  rw [B_mulVec, B_mulVec, mulVec_diagonal, mul_div_assoc]

theorem number (N : ℕ) (x : Site L) :
    hop N x x = diagonal (fun m => (occ m x : ℝ)) := by
  refine Matrix.mulVec_injective (funext fun v => B_injective L N ?_)
  funext X
  rw [B_hop, rawHop_mulVec, B_diag, occ_pack, ← sum_filter]
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun i hi => ?_
  rw [← (mem_filter.mp hi).2, Function.update_eq_self]

theorem number_total (L N : ℕ) : (∑ x : Site L, hop N x x) = (N : ℝ) • (1 : Op L N) := by
  ext m n
  by_cases h : m = n
  · subst n
    simp [Matrix.sum_apply, number, ← Nat.cast_sum, occupation_sum]
  · simp [Matrix.sum_apply, number, h]

theorem pack_update {X : Labels L (N+1)} {x : Site L} {m : Fock L N}
    (h : pack X = x ::ₛ m) {i : Fin (N+1)} (hi : X i = x) (y : Site L) :
    pack (Function.update X i y) = y ::ₛ m := by
  refine Sym.ext (Multiset.ext.mpr fun z => ?_)
  change occ _ z = _
  have ho := congrArg (fun n => occ n z) h
  rw [occ_pack, card_filter, ← add_sum_erase _ _ (mem_univ i)] at ho ⊢
  simp only [occ, Sym.coe_cons, Multiset.count_cons, hi, Function.update_self] at ho ⊢
  have he : (∑ k ∈ univ.erase i, if Function.update X i y k = z then 1 else 0) =
      ∑ k ∈ univ.erase i, if X k = z then 1 else 0 := by
    exact sum_congr rfl fun k hk => by rw [Function.update_of_ne (mem_erase.mp hk).1]
  rw [he]
  simp only [eq_comm (a := z)] at ho ⊢
  omega

theorem hop_row (x y : Site L) (m : Fock L N) (v : Fock L (N+1) → ℝ) :
    (hop (N+1) x y *ᵥ v) (x ::ₛ m) / Real.sqrt (copies (x ::ₛ m)) =
      (occ m x + (1:ℝ)) * (v (y ::ₛ m) / Real.sqrt (copies (y ::ₛ m))) := by
  obtain ⟨X,hX⟩ := pack_surjective L (N+1) (x ::ₛ m)
  have hs := congrFun (B_hop x y v) X
  rw [B_mulVec, hX, rawHop_mulVec, ← sum_filter] at hs
  have hc := occ_pack X x
  rw [hX, occ, Sym.coe_cons, Multiset.count_cons_self] at hc
  rw [hs, ← Nat.cast_one (R := ℝ), ← Nat.cast_add]
  change _ = ((Multiset.count x (m : Multiset (Site L)) + 1 : ℕ) : ℝ) * _
  rw [hc, ← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun i hi => by rw [B_mulVec, pack_update hX (mem_filter.mp hi).2]

/-- The square roots follow from the orbit normalization and adjointness. -/
theorem ladder_entry (x y : Site L) (m : Fock L N) :
    hop (N+1) x y (x ::ₛ m) (y ::ₛ m) = Real.sqrt ((occ m x + (1:ℝ)) * (occ m y + (1:ℝ))) := by
  have hx := hop_row x y m (Pi.single (y ::ₛ m) 1)
  have hy := hop_row y x m (Pi.single (x ::ₛ m) 1)
  simp only [mulVec_single_one, Matrix.col_apply, Pi.single_eq_same] at hx hy
  rw [← hop_transpose _ x y, transpose_apply] at hy
  have hpx := Real.sqrt_pos_of_pos (copies_pos (x ::ₛ m))
  have hpy := Real.sqrt_pos_of_pos (copies_pos (y ::ₛ m))
  have hn : 0 ≤ hop (N+1) x y (x ::ₛ m) (y ::ₛ m) := by
    rw [(div_eq_iff hpx.ne').mp hx]
    positivity
  have hm := congrArg₂ (· * ·) hx hy
  field_simp at hm
  rw [← hm, Real.sqrt_sq hn]

theorem ladder_other (x y : Site L) (m : Fock L N) (n : Fock L (N+1))
    (hn : n ≠ y ::ₛ m) : hop (N+1) x y (x ::ₛ m) n = 0 := by
  have hx := hop_row x y m (Pi.single n 1)
  rw [mulVec_single_one, Matrix.col_apply, Pi.single_eq_of_ne hn.symm, zero_div, mul_zero] at hx
  exact (div_eq_zero_iff.mp hx).resolve_right
    (Real.sqrt_pos_of_pos (copies_pos (x ::ₛ m))).ne'

theorem hop_empty (x y : Site L) (m : Fock L N) (h : occ m x = 0) (n : Fock L N) :
    hop N x y m n = 0 := by
  obtain ⟨X, rfl⟩ := pack_surjective L N m
  have hm := congrFun (B_hop x y (Pi.single n 1)) X
  rw [occ_pack, card_eq_zero] at h
  rw [B_mulVec, mulVec_single_one, Matrix.col_apply, rawHop_mulVec,
    ← sum_filter, h, sum_empty] at hm
  exact (div_eq_zero_iff.mp hm).resolve_right
    (Real.sqrt_pos_of_pos (copies_pos _)).ne'

end BH

end

/-!
## Cubic torus, connectivity, and the labelled Schrödinger equation
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem step_ne_zero (L : ℕ) (j : Axis) : step L j ≠ 0 := by
  intro h
  have he : (1 : ZMod (L+3)) = 0 := by simpa [step] using congrFun h j
  have hd := (ZMod.natCast_eq_zero_iff 1 (L+3)).mp (by simpa using he)
  exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) hd

theorem step_injective (L : ℕ) : Function.Injective (step L) := by
  intro j k h
  by_contra hn
  have hm : step L j = (0 : Site L) := by
    have he := congrFun h j
    simp only [step, Pi.single_eq_same, Pi.single_eq_of_ne hn] at he
    simp [step, he]
  exact step_ne_zero _ _ hm

theorem step_no_inverse (L : ℕ) (j k : Axis) : step L j + step L k ≠ 0 := by
  intro h
  have he := congrFun h j
  by_cases hne : j = k
  · subst k
    have hz : (2 : ZMod (L+3)) = 0 := by simpa [step, one_add_one_eq_two] using he
    have hd := (ZMod.natCast_eq_zero_iff 2 (L+3)).mp (by simpa using hz)
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) hd
  · have hz : (1 : ZMod (L+3)) = 0 := by simpa [step, hne] using he
    exact step_ne_zero L j (by simp [step, hz])

theorem unique_bond (x y : Site L) (j k : Axis) :
    (x = y ∧ x + step L j = y + step L k ∨
      x = y + step L k ∧ x + step L j = y) ↔ x = y ∧ j = k := by
  constructor
  · rintro (⟨rfl,h⟩ | ⟨rfl,h⟩)
    · exact ⟨rfl,step_injective _ (add_left_cancel h)⟩
    · rw [add_assoc] at h
      exact (step_no_inverse L k j (add_left_cancel (h.trans (add_zero _).symm))).elim
  · rintro ⟨rfl,rfl⟩
    exact Or.inl ⟨rfl,rfl⟩

def delta (i : Fin N) (j : Axis) : Labels L N := Pi.single i (step L j)

theorem update_add (X : Labels L N) (i : Fin N) (a : Site L) :
    Function.update X i (X i + a) = X + Pi.single i a := by
  funext k
  by_cases hk : k = i <;> simp [hk]

theorem sum_shift (F : Labels L N → ℝ) (D : Labels L N) :
    (∑ X, F (X + D)) = ∑ X, F X := Equiv.sum_comp (Equiv.addRight D) F

theorem sum_back (F : Labels L N → ℝ) (D : Labels L N) :
    (∑ X, F (X - D)) = ∑ X, F X := (Equiv.subRight D).sum_comp F

theorem sum_steps (x : Site L) : ∑ j, (x j).val • step L j = x := by
  simp only [step, ← Pi.single_smul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  exact Finset.univ_sum_single _

theorem delta_generate (X : Labels L N) :
    ∑ i, ∑ j, (X i j).val • (delta i j : Labels L N) = X := by
  have hd (i : Fin N) : (∑ j, (X i j).val • (delta i j : Labels L N)) =
      Pi.single i (X i) := by
    funext k
    by_cases hk : k = i
    · subst k
      simpa only [delta, ← Pi.single_smul, Finset.sum_apply, Pi.single_eq_same] using
        sum_steps (X i)
    · simp [delta, Finset.sum_apply, hk]
  simp_rw [hd]
  exact univ_sum_single _

theorem reach_closed (P : Labels L N → Prop) (X : Labels L N) (hX : P X)
    (hs : ∀ Y, P Y → ∀ i j, P (Y + delta i j)) (Y : Labels L N) : P Y := by
  let S := {D : Labels L N | ∀ Z, P Z → P (Z + D)}
  have ha {A B : Labels L N} (hA : A ∈ S) (hB : B ∈ S) : A + B ∈ S := by
    intro Z hZ
    rw [← add_assoc]
    exact hB _ (hA _ hZ)
  have h0 : (0 : Labels L N) ∈ S := fun Z hZ => by simpa
  have hstep (i : Fin N) (j : Axis) (n : ℕ) : n • (delta i j : Labels L N) ∈ S := by
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      rw [succ_nsmul]
      exact ha ih (fun Z hZ => hs Z hZ i j)
  have summ {α : Type} (s : Finset α) (f : α → Labels L N)
      (hf : ∀ a, f a ∈ S) : (∑ a ∈ s, f a) ∈ S := by
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | @insert a s ha' ih =>
      rw [sum_insert ha']
      exact ha (hf _) ih
  have hd : Y - X ∈ S := by
    rw [← delta_generate (Y - X)]
    exact summ _ _ fun i => summ _ _ fun j => hstep i j _
  simpa using hd X hX

theorem B_forward (v : Fock L N → ℝ) (X : Labels L N) (j : Axis) :
    (B L N *ᵥ forward L N j *ᵥ v) X = ∑ i, (B L N *ᵥ v) (X + delta i j) := by
  simp only [forward, sum_mulVec, mulVec_sum, Finset.sum_apply, B_hop, rawHop_mulVec]
  rw [sum_comm]
  simp [update_add, delta]

theorem B_backward (v : Fock L N → ℝ) (X : Labels L N) (j : Axis) :
    (B L N *ᵥ (forward L N j)ᵀ *ᵥ v) X = ∑ i, (B L N *ᵥ v) (X - delta i j) := by
  simp only [forward, transpose_sum, hop_transpose, sum_mulVec, mulVec_sum, Finset.sum_apply,
    B_hop, rawHop_mulVec]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_eq_single (X i - step L j)]
  · rw [sub_add_cancel, ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
    simp only [sub_eq_add_neg, update_add, delta, Pi.single_neg]
  intro x hx
  exact ite_eq_right (fun h => hx ((sub_eq_iff_eq_add).mpr h).symm)

theorem B_dia (v : Fock L N → ℝ) (X : Labels L N) (j : Axis) :
    (B L N *ᵥ dia L N j *ᵥ v) X =
      ∑ i, ((B L N *ᵥ v) (X + delta i j) + (B L N *ᵥ v) (X - delta i j)) := by
  rw [dia, add_mulVec, mulVec_add, Pi.add_apply, B_forward, B_backward, sum_add_distrib]

theorem B_skew (v : Fock L N → ℝ) (X : Labels L N) (j : Axis) :
    (B L N *ᵥ skew L N j *ᵥ v) X =
      ∑ i, ((B L N *ᵥ v) (X - delta i j) - (B L N *ᵥ v) (X + delta i j)) := by
  rw [skew, sub_mulVec, mulVec_sub, Pi.sub_apply, B_forward, B_backward, sum_sub_distrib]

theorem B_H (g : ℝ) (v : Fock L N → ℝ) (X : Labels L N) :
    (B L N *ᵥ H L N g *ᵥ v) X =
      g * pairs (pack X) * (B L N *ᵥ v) X -
      ∑ j, ∑ i, ((B L N *ᵥ v) (X + delta i j) + (B L N *ᵥ v) (X - delta i j)) := by
  simp only [H, sub_mulVec, mulVec_sub, Pi.sub_apply, B_diag, sum_mulVec,
    mulVec_sum, Finset.sum_apply, B_dia]

theorem pairs_nonneg (m : Fock L N) : 0 ≤ pairs m := by
  refine div_nonneg (sum_nonneg fun x _ => ?_) (by norm_num)
  rcases Nat.eq_zero_or_pos (occ m x) with h | h
  · simp [h]
  · exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast h))

theorem fock_H (L N : ℕ) {t : ℝ} (ht : 0 < t) (U : ℝ) :
    physical L N t U = -(t • ∑ j, dia L N j) +
      diagonal (fun m => U / 2 * ∑ x, (occ m x : ℝ) * (occ m x - 1)) := by
  rw [physical, H, smul_sub, sub_eq_neg_add, ← diagonal_smul]
  congr 2
  funext m
  rw [Pi.smul_apply, smul_eq_mul, pairs]
  field_simp

end BH

end

/-!
## Canonical spectral calculus, normalization, and the minimum principle
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

section Probabilities

variable {ι : Type} [Fintype ι] [Nonempty ι]

theorem minimum_exists (E : ι → ℝ) : ∃ i, ∀ k, E i ≤ E k := by
  obtain ⟨i, -, hi⟩ := exists_min_image univ E univ_nonempty
  exact ⟨i, fun k => hi k (mem_univ k)⟩

omit [Nonempty ι] in
theorem factor_nonneg (E : ι → ℝ) (T : ℝ) (i : ι) : 0 ≤ factor E T i := by
  unfold factor
  split_ifs <;> positivity

theorem Z_pos (E : ι → ℝ) (T : ℝ) : 0 < ∑ i, factor E T i := by
  obtain ⟨i,hi⟩ := minimum_exists E
  refine sum_pos' (fun k _ => factor_nonneg E T k) ⟨i,mem_univ i,?_⟩
  simp only [factor, hi, implies_true, ite_true]
  split <;> positivity

theorem prob_nonneg (E : ι → ℝ) (T : ℝ) (i : ι) : 0 ≤ prob E T i :=
  div_nonneg (factor_nonneg E T i) (Z_pos E T).le

theorem prob_sum (E : ι → ℝ) (T : ℝ) : ∑ i, prob E T i = 1 := by
  unfold prob
  rw [← sum_div, div_self (Z_pos E T).ne']

theorem prob_pos (E : ι → ℝ) {T : ℝ} (hT : 0 < T) (i : ι) : 0 < prob E T i := by
  refine div_pos ?_ (Z_pos E T)
  simp [factor, hT.ne', Real.exp_pos]

theorem prob_zero_iff (E : ι → ℝ) (i : ι) :
    0 < prob E 0 i ↔ ∀ k, E i ≤ E k := by
  unfold prob
  rw [lt_div_iff₀ (Z_pos _ _), zero_mul]
  by_cases h : ∀ k, E i ≤ E k <;> simp [factor,h]

theorem prob_antitone (E : ι → ℝ) {T : ℝ} (hT : 0 ≤ T) {i k : ι} (h : E i ≤ E k) :
    prob E T k ≤ prob E T i := by
  apply div_le_div_of_nonneg_right _ (Z_pos E T).le
  by_cases ht : T = 0
  · by_cases hk : ∀ j, E k ≤ E j
    · simp [factor, ht, hk, show ∀ j, E i ≤ E j from fun j => h.trans (hk j)]
    · simpa [factor, ht, hk] using factor_nonneg E 0 i
  · simp only [factor, ite_eq_right ht, Real.exp_le_exp]
    exact div_le_div_of_nonneg_right (neg_le_neg h) hT

omit [Nonempty ι] in
theorem prob_eq (E : ι → ℝ) (T : ℝ) {i k : ι} (h : E i = E k) :
    prob E T i = prob E T k := by
  unfold prob
  congr 1
  simp only [factor,h]

theorem line_nonneg (E : ι → ℝ) {T : ℝ} (hT : 0 ≤ T) (J : Matrix ι ι ℝ) (i k : ι) :
    0 ≤ line E T J i k := by
  unfold line
  split
  · exact le_rfl
  · rename_i h
    apply mul_nonneg _ (sq_nonneg _)
    rcases lt_or_gt_of_ne h with h|h
    · exact div_nonneg (sub_nonneg.mpr (prob_antitone E hT h.le)) (sub_nonneg.mpr h.le)
    · exact div_nonneg_of_nonpos (sub_nonpos.mpr (prob_antitone E hT h.le)) (sub_nonpos.mpr h.le)

end Probabilities

def mode (g : ℝ) (i : Fock L N) : Fock L N → ℝ := (modes L N g).col i

theorem modes_left (L N : ℕ) (g : ℝ) : (modes L N g)ᵀ * modes L N g = 1 := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact (H_hermitian L N g).eigenvectorUnitary.property.1

theorem modes_right (L N : ℕ) (g : ℝ) : modes L N g * (modes L N g)ᵀ = 1 := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact (H_hermitian L N g).eigenvectorUnitary.property.2

theorem mode_ortho (g : ℝ) (i k : Fock L N) :
    mode g i ⬝ᵥ mode g k = if i = k then 1 else 0 := by
  rw [← Matrix.one_apply, ← modes_left L N g]
  rfl

theorem mode_unit (g : ℝ) (i : Fock L N) : mode g i ⬝ᵥ mode g i = 1 := by
  rw [mode_ortho, ite_eq_left_iff]
  simp

theorem spectral (L N : ℕ) (g : ℝ) :
    H L N g = modes L N g * diagonal (energies L N g) * (modes L N g)ᵀ := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact (H_hermitian L N g).spectral_theorem

theorem mode_eigen (g : ℝ) (i : Fock L N) :
    H L N g *ᵥ mode g i = energies L N g i • mode g i := by
  have he : mode g i = ((H_hermitian L N g).eigenvectorBasis i).ofLp := by
    funext k
    exact (H_hermitian L N g).eigenvectorUnitary_apply k i
  rw [he]
  exact (H_hermitian L N g).mulVec_eigenvectorBasis i

theorem H_symm (L N : ℕ) (g : ℝ) : (H L N g)ᵀ = H L N g :=
  Matrix.isHermitian_iff_isSymm.mp (H_hermitian _ _ _)

theorem state_symm (L N : ℕ) (g T : ℝ) : (state L N g T)ᵀ = state L N g T := by
  rw [state, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose,
    Matrix.mul_assoc]

theorem state_pos (L N : ℕ) (g T : ℝ) : (state L N g T).PosSemidef := by
  rw [state, ← conjTranspose_eq_transpose_of_trivial]
  exact (PosSemidef.diagonal fun i => prob_nonneg (energies L N g) T i).mul_mul_conjTranspose_same _

theorem state_trace (L N : ℕ) (g T : ℝ) : (state L N g T).trace = 1 := by
  rw [state, trace_mul_cycle, modes_left, one_mul, trace_diagonal, prob_sum]

section RealMatrices

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem sandwich_entry (U A : Matrix ι ι ℝ) (i k : ι) :
    (Uᵀ * A * U) i k = U.col i ⬝ᵥ A *ᵥ U.col k := by
  rw [Matrix.mul_assoc]
  rfl

theorem trace_spectral (U A : Matrix ι ι ℝ) (p : ι → ℝ) :
    (U * diagonal p * Uᵀ * A).trace = ∑ i, p i * (U.col i ⬝ᵥ A *ᵥ U.col i) := by
  rw [Matrix.mul_assoc, trace_mul_cycle]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal,
    sandwich_entry, mul_comm]

theorem reframe (U : Matrix ι ι ℝ) (hU : U * Uᵀ = 1) (A : Matrix ι ι ℝ) :
    U * (Uᵀ * A * U) * Uᵀ = A := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, one_mul, Matrix.mul_assoc, hU, mul_one]

theorem exp_spectral (U : Matrix ι ι ℝ) (hU : Uᵀ * U = 1) (E : ι → ℝ) (r : ℝ) :
    NormedSpace.exp (r • (U * diagonal E * Uᵀ)) =
      U * diagonal (fun i => Real.exp (r * E i)) * Uᵀ := by
  have hu : U⁻¹ = Uᵀ := Matrix.inv_eq_left_inv hU
  have hi : IsUnit U := ⟨⟨U, Uᵀ, mul_eq_one_comm.mp hU, hU⟩, rfl⟩
  rw [← hu, ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul,
    Matrix.exp_conj _ _ hi, Matrix.exp_diagonal]
  congr 3
  funext i
  rw [Pi.coe_exp, Pi.smul_apply, smul_eq_mul, Real.exp_eq_exp_ℝ]

theorem exp_trace (U : Matrix ι ι ℝ) (hU : Uᵀ * U = 1) (E : ι → ℝ) (r : ℝ) :
    (NormedSpace.exp (r • (U * diagonal E * Uᵀ))).trace =
      ∑ i, Real.exp (r * E i) := by
  rw [exp_spectral U hU, trace_mul_cycle, hU, one_mul, trace_diagonal]

end RealMatrices

theorem avg_eq (g T : ℝ) (A : Op L N) :
    avg g T A = ∑ i, prob (energies L N g) T i * (mode g i ⬝ᵥ A *ᵥ mode g i) :=
  trace_spectral _ _ _

theorem avg_one (L N : ℕ) (g T : ℝ) : avg g T (1 : Op L N) = 1 := by
  rw [avg, mul_one, state_trace]

theorem avg_add (g T : ℝ) (A D : Op L N) : avg g T (A + D) = avg g T A + avg g T D := by
  rw [avg, mul_add, trace_add]
  rfl

theorem avg_sub (g T : ℝ) (A D : Op L N) : avg g T (A - D) = avg g T A - avg g T D := by
  rw [avg, mul_sub, trace_sub]
  rfl

theorem avg_smul (g T s : ℝ) (A : Op L N) : avg g T (s • A) = s * avg g T A := by
  rw [avg, Matrix.mul_smul, trace_smul, smul_eq_mul]
  rfl

theorem avg_sum {ι : Type} (g T : ℝ) (s : Finset ι) (f : ι → Op L N) :
    avg g T (∑ i ∈ s, f i) = ∑ i ∈ s, avg g T (f i) := by
  simp only [avg, Finset.mul_sum, trace_sum]

theorem avg_transpose (g T : ℝ) (A : Op L N) : avg g T Aᵀ = avg g T A := by
  rw [avg, ← trace_transpose, transpose_mul, transpose_transpose, state_symm, trace_mul_comm]
  rfl

theorem avg_energy (L N : ℕ) (g T : ℝ) :
    avg g T (H L N g) = ∑ i, prob (energies L N g) T i * energies L N g i := by
  simp only [avg_eq, mode_eigen, dotProduct_smul, mode_unit, smul_eq_mul, mul_one]

theorem boltzmann (L N : ℕ) (g : ℝ) {T : ℝ} (hT : 0 < T) :
    NormedSpace.exp ((-T⁻¹) • H L N g) =
      modes L N g * diagonal (factor (energies L N g) T) * (modes L N g)ᵀ := by
  rw [spectral, exp_spectral _ (modes_left L N g)]
  congr 3
  funext i
  rw [factor, ite_eq_right hT.ne', div_eq_mul_inv, neg_mul, neg_mul, mul_comm]

theorem partition_pos (L N : ℕ) (g : ℝ) {T : ℝ} (hT : 0 < T) :
    0 < (NormedSpace.exp ((-T⁻¹) • H L N g)).trace := by
  rw [boltzmann L N g hT, trace_mul_cycle, modes_left, one_mul, trace_diagonal]
  exact Z_pos _ _

theorem state_eq_gibbs (L N : ℕ) (g : ℝ) {T : ℝ} (hT : 0 < T) :
    state L N g T = let R := NormedSpace.exp ((-T⁻¹) • H L N g)
                    R.trace⁻¹ • R := by
  dsimp only
  rw [state, boltzmann L N g hT, trace_mul_cycle, modes_left, one_mul, trace_diagonal,
    ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
  congr 3
  funext i
  rw [Pi.smul_apply, smul_eq_mul, prob, div_eq_mul_inv, mul_comm]

theorem diag_H (L N : ℕ) (g : ℝ) :
    (modes L N g)ᵀ * H L N g * modes L N g = diagonal (energies L N g) := by
  rw [spectral, ← Matrix.mul_assoc, ← Matrix.mul_assoc, modes_left, one_mul,
    Matrix.mul_assoc, modes_left, mul_one]

theorem state_centralizer {g : ℝ} {A : Op L N} (ha : H L N g * A = A * H L N g) (T : ℝ) :
    state L N g T * A = A * state L N g T := by
  let U := modes L N g
  let M := Uᵀ * A * U
  let E := energies L N g
  have hU : U * Uᵀ = 1 := modes_right L N g
  have hD : diagonal E * M = M * diagonal E := by
    change diagonal (energies L N g) * (Uᵀ * A * U) =
      (Uᵀ * A * U) * diagonal (energies L N g)
    rw [← diag_H]
    change Uᵀ * H L N g * U * (Uᵀ * A * U) = Uᵀ * A * U * (Uᵀ * H L N g * U)
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᵀ, ← Matrix.mul_assoc U Uᵀ, hU, one_mul, one_mul,
      ← Matrix.mul_assoc (H L N g), ha, Matrix.mul_assoc]
  have hM : diagonal (prob E T) * M = M * diagonal (prob E T) := by
    ext i k
    have he := congrArg (fun D => D i k) hD
    change (diagonal E * M) i k = (M * diagonal E) i k at he
    rw [diagonal_mul, mul_diagonal, mul_comm] at he ⊢
    by_cases h : M i k = 0
    · simp [h]
    rw [prob_eq E T (mul_left_cancel₀ h he)]
  change U * diagonal (prob E T) * Uᵀ * A = A * (U * diagonal (prob E T) * Uᵀ)
  have hL : M * Uᵀ = Uᵀ * A := by
    rw [show M = Uᵀ * A * U from rfl, Matrix.mul_assoc, hU, mul_one]
  have hR : U * M = A * U := by
    rw [show M = Uᵀ * A * U from rfl, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, one_mul]
  rw [Matrix.mul_assoc _ Uᵀ A, ← hL, ← Matrix.mul_assoc, Matrix.mul_assoc U _ M, hM,
    ← Matrix.mul_assoc, hR, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

theorem diagonal_form (g : ℝ) (v : Fock L N → ℝ) (p : Fock L N → ℝ) :
    v ⬝ᵥ (modes L N g * diagonal p * (modes L N g)ᵀ) *ᵥ v =
      ∑ i, p i * (((modes L N g)ᵀ *ᵥ v) i)^2 := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, dotProduct]
  exact sum_congr rfl fun i _ => by rw [mulVec_diagonal]; ring

theorem parseval (g : ℝ) (v : Fock L N → ℝ) :
    ∑ i, (((modes L N g)ᵀ *ᵥ v) i)^2 = v ⬝ᵥ v := by
  simpa only [one_mul, diagonal_one, mul_one, modes_right, one_mulVec] using
    (diagonal_form g v (fun _ => 1)).symm

theorem energy_gap_sum (g e : ℝ) (v : Fock L N → ℝ) :
    v ⬝ᵥ H L N g *ᵥ v - e * (v ⬝ᵥ v) =
      ∑ i, (energies L N g i - e) * (((modes L N g)ᵀ *ᵥ v) i)^2 := by
  rw [spectral, diagonal_form, ← parseval g v, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => (sub_mul _ _ _).symm

theorem min_energy {g e : ℝ} (h : ∀ i, e ≤ energies L N g i) (v : Fock L N → ℝ) :
    e * (v ⬝ᵥ v) ≤ v ⬝ᵥ H L N g *ᵥ v := by
  rw [← sub_nonneg, energy_gap_sum]
  exact sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (h i)) (sq_nonneg _)

theorem eigen_of_min {g e : ℝ} (h : ∀ i, e ≤ energies L N g i) {v : Fock L N → ℝ}
    (hv : v ⬝ᵥ H L N g *ᵥ v ≤ e * (v ⬝ᵥ v)) :
    H L N g *ᵥ v = e • v := by
  have he := sub_eq_zero.mpr (le_antisymm hv (min_energy h v))
  rw [energy_gap_sum, sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (sub_nonneg.mpr (h i)) (sq_nonneg _))] at he
  let U := modes L N g
  have hd : diagonal (energies L N g) *ᵥ Uᵀ *ᵥ v = e • (Uᵀ *ᵥ v) := by
    funext i
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    rcases mul_eq_zero.mp (he i (mem_univ _)) with h1|h1
    · rw [sub_eq_zero.mp h1]
    · rw [show (Uᵀ *ᵥ v) i = 0 from sq_eq_zero_iff.mp h1, mul_zero, mul_zero]
  rw [spectral, ← mulVec_mulVec, ← mulVec_mulVec, hd, mulVec_smul, mulVec_mulVec,
    modes_right, one_mulVec]

end BH

end

/-!
## Dirichlet form and simplicity of the strictly positive ground state
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

def grad (f : Labels L N → ℝ) (j : Axis) : ℝ :=
  ∑ i : Fin N, ∑ X, (f (X + delta i j) - f X)^2

theorem grad_nonneg (f : Labels L N → ℝ) (j : Axis) : 0 ≤ grad f j :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem grad_zero_iff (f : Labels L N → ℝ) (j : Axis) :
    grad f j = 0 ↔ ∀ i X, f (X + delta i j) = f X := by
  simp only [grad, sum_eq_zero_iff_of_nonneg
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg (_ : ℝ)),
    sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg (_ : ℝ)),
    sq_eq_zero_iff, sub_eq_zero, mem_univ, forall_const]

theorem grad_eq (f : Labels L N → ℝ) (D : Labels L N) :
    (∑ X, (f (X + D) - f X)^2) =
      2 * (f ⬝ᵥ f) - ∑ X, f X * (f (X + D) + f (X - D)) := by
  have he : (∑ X, f X * f (X - D)) = ∑ X, f (X + D) * f X := by
    simpa only [add_sub_cancel_right] using (sum_shift (fun X => f X * f (X - D)) D).symm
  have he' := sum_shift (fun X => f X ^ 2) D
  simp only [sub_sq, sum_sub_distrib, sum_add_distrib, mul_add, mul_assoc, ← mul_sum,
    he, he', dotProduct]
  simp only [sq]
  rw [show (∑ X, f X * f (X + D)) = ∑ X, f (X + D) * f X from
    sum_congr rfl fun _ _ => mul_comm _ _]
  ring

theorem dia_form (v : Fock L N → ℝ) (j : Axis) :
    v ⬝ᵥ dia L N j *ᵥ v = 2 * N * (v ⬝ᵥ v) - grad (B L N *ᵥ v) j := by
  rw [← B_pair v (dia L N j *ᵥ v)]
  simp only [grad, grad_eq, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  conv_lhs => rw [dotProduct]
  simp_rw [B_dia, mul_sum, B_pair]
  rw [sum_comm]
  ring

theorem energy_form (g : ℝ) (v : Fock L N → ℝ) :
    v ⬝ᵥ H L N g *ᵥ v = (∑ m, g * pairs m * (v m)^2) -
      6 * N * (v ⬝ᵥ v) + ∑ j, grad (B L N *ᵥ v) j := by
  rw [H, sub_mulVec, dotProduct_sub, sum_mulVec, dotProduct_sum]
  have hd : v ⬝ᵥ diagonal (fun m => g * pairs m) *ᵥ v = ∑ m, g * pairs m * (v m)^2 := by
    exact sum_congr rfl fun i _ => by rw [mulVec_diagonal]; ring
  simp only [hd, dia_form, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat]
  ring

theorem kinetic_floor {g : ℝ} (hg : 0 ≤ g) (v : Fock L N → ℝ) :
    -(6 * N) * (v ⬝ᵥ v) ≤ v ⬝ᵥ H L N g *ᵥ v := by
  rw [energy_form]
  have hp : 0 ≤ ∑ m, g * pairs m * (v m)^2 :=
    sum_nonneg fun m _ => mul_nonneg (mul_nonneg hg (pairs_nonneg _)) (sq_nonneg _)
  linarith only [hp, show 0 ≤ ∑ j, grad (B L N *ᵥ v) j from
    sum_nonneg fun _ _ => grad_nonneg _ _]

theorem B_abs (v : Fock L N → ℝ) :
    B L N *ᵥ (fun m => |v m|) = (fun X => |(B L N *ᵥ v) X|) := by
  funext X
  rw [B_mulVec, B_mulVec, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]

theorem abs_energy (g : ℝ) (v : Fock L N → ℝ) :
    (fun m => |v m|) ⬝ᵥ H L N g *ᵥ (fun m => |v m|) ≤ v ⬝ᵥ H L N g *ᵥ v := by
  have ha : (fun m => |v m|) ⬝ᵥ (fun m => |v m|) = v ⬝ᵥ v := by
    simp only [dotProduct, ← sq, sq_abs]
  rw [energy_form, energy_form, ha, B_abs]
  simp only [sq_abs]
  refine add_le_add_right (sum_le_sum fun j _ => sum_le_sum fun i _ => sum_le_sum fun X _ => ?_) _
  rw [sq_le_sq]
  exact abs_abs_sub_abs_le_abs_sub _ _

theorem abs_unit (v : Fock L N → ℝ) :
    (fun m => |v m|) ⬝ᵥ (fun m => |v m|) = v ⬝ᵥ v := by
  simp only [dotProduct, ← sq, sq_abs]

theorem zeros_propagate {g e : ℝ} {v : Fock L N → ℝ} (hn : ∀ m, 0 ≤ v m)
    (hv : H L N g *ᵥ v = e • v) {m : Fock L N} (hm : v m = 0) : v = 0 := by
  let f := B L N *ᵥ v
  have hf : ∀ X, 0 ≤ f X := fun X => by
    unfold f
    rw [B_mulVec]
    exact div_nonneg (hn _) (Real.sqrt_nonneg _)
  have hs : ∀ X, f X = 0 → ∀ i j, f (X + delta i j) = 0 := by
    intro X hX i j
    have he := B_H g v X
    rw [hv, mulVec_smul, Pi.smul_apply, smul_eq_mul] at he
    change e * f X = g * pairs (pack X) * f X - ∑ j, ∑ i,
      (f (X + delta i j) + f (X - delta i j)) at he
    rw [hX, mul_zero, mul_zero, zero_sub, eq_neg_iff_add_eq_zero, zero_add] at he
    have h0 := (sum_eq_zero_iff_of_nonneg
      (fun j _ => sum_nonneg fun i _ => add_nonneg (hf (X + delta i j)) (hf (X - delta i j)))).mp he j
        (mem_univ _)
    have h1 := (sum_eq_zero_iff_of_nonneg
      (fun i _ => add_nonneg (hf (X + delta i j)) (hf (X - delta i j)))).mp h0 i (mem_univ _)
    exact (add_eq_zero_iff_of_nonneg (hf _) (hf _)).mp h1 |>.1
  obtain ⟨X,hX⟩ := pack_surjective L N m
  have h0 : f X = 0 := by
    change (B L N *ᵥ v) X = 0
    rw [B_mulVec, hX, hm, zero_div]
  apply B_injective L N
  rw [mulVec_zero]
  exact funext (reach_closed (fun Y => f Y = 0) X h0 hs)

theorem ground_zero {g e : ℝ} (hmin : ∀ i, e ≤ energies L N g i)
    {v : Fock L N → ℝ} (hv : H L N g *ᵥ v = e • v)
    {m : Fock L N} (hm : v m = 0) : v = 0 := by
  have ha := abs_energy g v
  rw [hv, dotProduct_smul, smul_eq_mul, ← abs_unit v] at ha
  have hz := zeros_propagate (v := fun m => |v m|) (fun m => abs_nonneg (v m))
    (eigen_of_min hmin ha) (m := m) (by simp [hm])
  exact funext fun n => abs_eq_zero.mp (congrFun hz n)

theorem ground_simple {g e : ℝ} (hmin : ∀ i, e ≤ energies L N g i)
    {v w : Fock L N → ℝ} (hv : H L N g *ᵥ v = e • v) (hw : H L N g *ᵥ w = e • w)
    (hn : w ≠ 0) : ∃ r : ℝ, v = r • w := by
  obtain ⟨m, hm⟩ := Function.ne_iff.mp hn
  change w m ≠ 0 at hm
  let r := v m / w m
  have hz : H L N g *ᵥ (v - r • w) = e • (v - r • w) := by
    rw [mulVec_sub, mulVec_smul, hv, hw, smul_sub, smul_comm r]
  refine ⟨r, sub_eq_zero.mp (ground_zero hmin hz (m := m) ?_)⟩
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hm, sub_self]

theorem min_unique {g : ℝ} {i k : Fock L N}
    (hi : ∀ a, energies L N g i ≤ energies L N g a)
    (hk : ∀ a, energies L N g k ≤ energies L N g a) : i = k := by
  have he := le_antisymm (hi k) (hk i)
  have hn : mode g k ≠ 0 := by
    intro h
    have h1 := mode_unit g k
    rw [h, zero_dotProduct] at h1
    exact zero_ne_one h1
  have hev := mode_eigen g k
  rw [← he] at hev
  obtain ⟨r,hr⟩ := ground_simple hi (mode_eigen g i) hev hn
  by_contra h
  have h0 := mode_ortho g i k
  rw [ite_eq_right h, hr, smul_dotProduct, mode_unit, smul_eq_mul, mul_one] at h0
  have h1 := mode_unit g i
  rw [hr, h0, zero_smul, zero_dotProduct] at h1
  exact zero_ne_one h1

theorem unique_ground (L N : ℕ) (g : ℝ) :
    ∃! i, ∀ k, energies L N g i ≤ energies L N g k := by
  obtain ⟨i,hi⟩ := minimum_exists (energies L N g)
  exact ⟨i,hi,fun _ hk => min_unique hk hi⟩

theorem positive_ground (L N : ℕ) (g : ℝ) :
    ∃ e : ℝ, ∃ v : Fock L N → ℝ, (∀ i, e ≤ energies L N g i) ∧
      H L N g *ᵥ v = e • v ∧ v ⬝ᵥ v = 1 ∧ ∀ m, 0 < v m := by
  obtain ⟨i,hi,-⟩ := unique_ground L N g
  let v := fun m => |mode g i m|
  have hu : v ⬝ᵥ v = 1 := (abs_unit _).trans (mode_unit g i)
  have hv : H L N g *ᵥ v = energies L N g i • v := by
    apply eigen_of_min hi
    rw [hu]
    have h := abs_energy g (mode g i)
    rw [mode_eigen, dotProduct_smul, smul_eq_mul, mode_unit] at h
    exact h
  refine ⟨_,v,hi,hv,hu,fun m => lt_of_le_of_ne (abs_nonneg _) fun h => ?_⟩
  have hz := ground_zero hi hv (m := m) h.symm
  rw [hz, zero_dotProduct] at hu
  exact zero_ne_one hu

theorem prob_ground {g : ℝ} {i : Fock L N} (hi : ∀ a, energies L N g i ≤ energies L N g a)
    (k : Fock L N) : prob (energies L N g) 0 k = if k = i then 1 else 0 := by
  have hf : ∀ j, factor (energies L N g) 0 j = if j = i then 1 else 0 := by
    intro j
    have hm : (∀ a, energies L N g j ≤ energies L N g a) ↔ j = i :=
      ⟨fun h => min_unique h hi, fun h => h.symm ▸ hi⟩
    simp [factor,hm]
  simp [prob,hf]

theorem avg_ground {g : ℝ} {i : Fock L N} (hi : ∀ a, energies L N g i ≤ energies L N g a)
    (A : Op L N) : avg g 0 A = mode g i ⬝ᵥ A *ᵥ mode g i := by
  simp [avg_eq, prob_ground hi, ite_mul]

theorem state_ground {g : ℝ} {i : Fock L N} (hi : ∀ a, energies L N g i ≤ energies L N g a)
    (m n : Fock L N) : state L N g 0 m n = mode g i m * mode g i n := by
  rw [state, Matrix.mul_apply]
  simp only [mul_diagonal, prob_ground hi, transpose_apply, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  rfl

theorem unit_ground_state (L N : ℕ) (g : ℝ) :
    ∃ e : ℝ, ∃ v : Fock L N → ℝ, (∀ w, e * (w ⬝ᵥ w) ≤ w ⬝ᵥ H L N g *ᵥ w) ∧
      H L N g *ᵥ v = e • v ∧ v ⬝ᵥ v = 1 ∧ (∀ m, 0 < v m) ∧
      (∀ w, H L N g *ᵥ w = e • w → ∃ r : ℝ, w = r • v) ∧
      ∀ m n, state L N g 0 m n = v m * v n := by
  obtain ⟨e,v,hmin,hv,hu,hp⟩ := positive_ground L N g
  have nz : v ≠ 0 := by
    intro h
    rw [h, zero_dotProduct] at hu
    exact zero_ne_one hu
  refine ⟨e,v,min_energy hmin,hv,hu,hp,fun _ hw => ground_simple hmin hw hv nz,?_⟩
  obtain ⟨i,hi,-⟩ := unique_ground L N g
  have he : energies L N g i = e := by
    apply le_antisymm _ (hmin _)
    have h := min_energy hi v
    rw [hv, dotProduct_smul, smul_eq_mul, hu, mul_one, mul_one] at h
    exact h
  have hM := mode_eigen g i
  rw [he] at hM
  obtain ⟨r,hr⟩ := ground_simple hmin hM hv nz
  have h1 := mode_unit g i
  rw [hr, smul_dotProduct, dotProduct_smul, hu, smul_eq_mul, smul_eq_mul, mul_one] at h1
  intro m n
  rw [state_ground hi, hr, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    mul_mul_mul_comm, h1, one_mul]

end BH

end

/-!
## Translation invariance, the one-particle density matrix, and the optical sum rule
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

def translate (N : ℕ) (a : Site L) : Op L N :=
  (B L N)ᵀ * (Matrix.of fun X Y : Labels L N =>
    if X + (fun _ => a) = Y then (1 : ℝ) else 0) * B L N

theorem B_translate (a : Site L) (v : Fock L N → ℝ) (X : Labels L N) :
    (B L N *ᵥ translate N a *ᵥ v) X = (B L N *ᵥ v) (X + fun _ => a) := by
  let C : Matrix (Labels L N) (Labels L N) ℝ :=
    Matrix.of fun Y Z => if Y + (fun _ => a) = Z then 1 else 0
  have hc (Y : Labels L N) :
      (C *ᵥ B L N *ᵥ v) Y = (B L N *ᵥ v) (Y + fun _ => a) := by
    simp [C, Matrix.mulVec, dotProduct, ite_mul]
  have hf : ∀ σ : Equiv.Perm (Fin N), ∀ Y, (C *ᵥ B L N *ᵥ v) (Y ∘ σ) =
      (C *ᵥ B L N *ᵥ v) Y := by
    intro σ Y
    rw [hc,hc,B_mulVec,B_mulVec]
    change v (pack ((Y + fun _ => a) ∘ σ)) / Real.sqrt (copies (pack ((Y + fun _ => a) ∘ σ))) = _
    rw [pack_perm]
  change (B L N *ᵥ ((B L N)ᵀ * C * B L N) *ᵥ v) X = _
  rw [← mulVec_mulVec, ← mulVec_mulVec, projection_fixes hf, hc]

theorem translate_inverse (N : ℕ) (a : Site L) :
    translate N a * translate N (-a) = 1 := by
  apply Matrix.mulVec_injective
  funext v
  apply B_injective
  funext X
  rw [← mulVec_mulVec, B_translate, B_translate, one_mulVec, add_assoc,
    show (fun _ : Fin N => a) + (fun _ => -a) = (0 : Labels L N) from
      funext fun _ => add_neg_cancel _, add_zero]

theorem translate_hop (N : ℕ) (a x y : Site L) :
    translate N a * hop N (x + a) (y + a) = hop N x y * translate N a := by
  apply Matrix.mulVec_injective
  funext v
  apply B_injective
  funext X
  rw [← mulVec_mulVec, ← mulVec_mulVec, B_translate, B_hop, B_hop,
    rawHop_mulVec, rawHop_mulVec]
  refine sum_congr rfl fun i _ => ?_
  have he : Function.update (X + fun _ => a) i (y + a) =
      Function.update X i y + fun _ => a := by
    funext k
    by_cases h : k = i <;> simp [h]
  simp only [Pi.add_apply, add_left_inj, he, B_translate]

theorem pairs_translate (a : Site L) (X : Labels L N) :
    pairs (pack (X + fun _ => a)) = pairs (pack X) := by
  unfold pairs
  congr 1
  symm
  refine Fintype.sum_equiv (Equiv.addRight a) _ _ fun x => ?_
  change _ = (occ (pack (X + fun _ => a)) (x+a) : ℝ) * (occ (pack (X + fun _ => a)) (x+a) - (1:ℝ))
  simp only [occ_pack, Pi.add_apply, add_left_inj]

theorem translate_H (N : ℕ) (g : ℝ) (a : Site L) :
    H L N g * translate N a = translate N a * H L N g := by
  apply Matrix.mulVec_injective
  funext v
  apply B_injective
  funext X
  rw [← mulVec_mulVec, ← mulVec_mulVec, B_H, B_translate, B_translate, B_H, pairs_translate]
  simp only [B_translate, sub_eq_add_neg, add_right_comm X (fun _ => a)]

theorem gamma_translate (N : ℕ) (g T : ℝ) (a x y : Site L) :
    gamma N g T (x + a) (y + a) = gamma N g T x y := by
  let S := translate N a
  let R := translate N (-a)
  have hRS : R * S = 1 := mul_eq_one_comm.mp (translate_inverse N a)
  have hSR : S * R = 1 := translate_inverse N a
  have he : hop N (x + a) (y + a) = R * (hop N x y * S) := by
    rw [← translate_hop N a x y, ← Matrix.mul_assoc, hRS, one_mul]
  rw [gamma, gamma, avg, avg, he, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, trace_mul_cycle _ _ S, ← Matrix.mul_assoc, ← state_centralizer (translate_H N g a) T, Matrix.mul_assoc _ S R,
    hSR, mul_one]

theorem gamma_symm (N : ℕ) (g T : ℝ) (x y : Site L) :
    gamma N g T x y = gamma N g T y x := by
  rw [gamma, gamma, ← hop_transpose _ x y, avg_transpose]

theorem gamma_trace (L N : ℕ) (g T : ℝ) : ∑ x : Site L, gamma N g T x x = N := by
  unfold gamma
  rw [← avg_sum, number_total, avg_smul, avg_one, mul_one]

theorem gamma_diag (N : ℕ) (g T : ℝ) (x : Site L) : gamma N g T x x = rho L N := by
  have he (y : Site L) : gamma N g T y y = gamma N g T x x := by
    simpa only [add_sub_cancel] using gamma_translate N g T (y-x) x x
  have h := gamma_trace L N g T
  rw [sum_congr rfl (fun y _ => he y), sum_const, card_univ, nsmul_eq_mul, mul_comm] at h
  exact (eq_div_iff (volume_pos L).ne').mpr h

theorem gamma_rowsum (N : ℕ) (g T : ℝ) (x : Site L) :
    ∑ y, gamma N g T x y = q L N g T * N := by
  have he (z : Site L) : ∑ y, gamma N g T z y = ∑ y, gamma N g T x y := by
    symm
    refine Fintype.sum_equiv (Equiv.addRight (z-x)) _ _ fun y => ?_
    change _ = gamma N g T z (y + (z-x))
    simpa only [add_sub_cancel] using (gamma_translate N g T (z-x) x y).symm
  by_cases hN : N = 0
  · subst N
    have ht : (∑ z : Site L, ∑ y, gamma 0 g T z y) = 0 := by
      have hz : ∀ (x y : Site L), hop 0 x y = 0 := by
        intro u v
        simp [hop]
      simp [gamma,hz,avg]
    rw [sum_congr rfl (fun z _ => he z), sum_const, card_univ, nsmul_eq_mul] at ht
    rw [Nat.cast_zero, mul_zero]
    exact (mul_eq_zero.mp ht).resolve_left (volume_pos _).ne'
  unfold q
  rw [sum_congr rfl (fun z _ => he z), sum_const, card_univ, nsmul_eq_mul]
  change _ = (volume L * _) / (volume L * N) * _
  have hv := volume_pos L
  field_simp

/-- Averaging one marked coordinate keeps all the N particle labels. -/
theorem sum_saved (i : Fin N) (x : Site L) (F : Labels L N → ℝ) :
    volume L * (∑ X, if X i = x then F X else 0) =
      ∑ X, F (Function.update X i x) := by
  have he (a : Site L) := sum_shift (fun X => if X i = x then F X else 0) (Pi.single i a)
  calc
    _ = ∑ a : Site L, ∑ X : Labels L N,
          if (X + (Pi.single i a : Labels L N)) i = x then F (X + Pi.single i a) else 0 := by
        simp_rw [he]
        rw [sum_const, card_univ, nsmul_eq_mul]
        rfl
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun X _ => ?_
      rw [Fintype.sum_eq_single (x - X i)]
      · simp only [Pi.add_apply, Pi.single_eq_same, add_sub_cancel, ite_true]
        have hh := update_add X i (x - X i)
        rw [add_sub_cancel] at hh
        rw [hh]
      intro a ha
      apply ite_eq_right
      simp only [Pi.add_apply, Pi.single_eq_same]
      intro h
      apply ha
      exact eq_sub_of_add_eq' h

theorem hop_pair (v w : Fock L N → ℝ) (x y : Site L) :
    volume L * (v ⬝ᵥ hop N x y *ᵥ w) =
      ∑ i : Fin N, ∑ X : Labels L N, (B L N *ᵥ v) (Function.update X i x) *
        (B L N *ᵥ w) (Function.update X i y) := by
  rw [← B_pair v (hop N x y *ᵥ w), B_hop, dotProduct]
  simp_rw [rawHop_mulVec, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have hs := sum_saved i x (fun X => (B L N *ᵥ v) X * (B L N *ᵥ w) (Function.update X i y))
  simp only [Function.update_idem] at hs
  rw [← hs, mul_sum]
  exact sum_congr rfl fun X _ => by rw [mul_ite, mul_zero]

abbrev Tag (L N : ℕ) := Fock L N × Fin N × Labels L N

def vector (N : ℕ) (g T : ℝ) (x : Site L) (u : Tag L N) : ℝ :=
  Real.sqrt (prob (energies L N g) T u.1 / volume L) *
    (B L N *ᵥ mode g u.1) (Function.update u.2.2 u.2.1 x)

theorem gamma_gram (N : ℕ) (g T : ℝ) (x y : Site L) :
    gamma N g T x y = vector N g T x ⬝ᵥ vector N g T y := by
  rw [gamma, avg_eq, dotProduct, Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_div_cancel_left₀ (mode g k ⬝ᵥ hop N x y *ᵥ mode g k) (volume_pos L).ne', hop_pair,
    Fintype.sum_prod_type]
  simp_rw [sum_div, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun X _ => ?_
  unfold vector
  dsimp only
  rw [mul_mul_mul_comm (Real.sqrt _), Real.mul_self_sqrt (div_nonneg (prob_nonneg _ _ _)
    (volume_pos _).le)]
  ring

def mean (L N : ℕ) (g T : ℝ) : Tag L N → ℝ :=
  (volume L)⁻¹ • ∑ x, vector N g T x

theorem mean_pair (N : ℕ) (g T : ℝ) (x : Site L) :
    vector N g T x ⬝ᵥ mean L N g T = rho L N * q L N g T := by
  simp only [mean, dotProduct_smul, dotProduct_sum, ← gamma_gram, gamma_rowsum, smul_eq_mul]
  unfold rho
  ring

theorem mean_sq (L N : ℕ) (g T : ℝ) :
    mean L N g T ⬝ᵥ mean L N g T = rho L N * q L N g T := by
  conv_lhs => lhs; rw [mean]
  rw [smul_dotProduct, smul_eq_mul, sum_dotProduct]
  simp only [mean_pair, sum_const, card_univ, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (volume_pos L).ne' _

theorem vector_pair (N : ℕ) (g T : ℝ) (x : Site L) :
    vector N g T x ⬝ᵥ vector N g T x = rho L N := by rw [← gamma_gram, gamma_diag]

theorem norm_sq_nonneg {α : Type} [Fintype α] (v : α → ℝ) : 0 ≤ v ⬝ᵥ v :=
  sum_nonneg fun _ _ => mul_self_nonneg _

theorem gamma_le (N : ℕ) (g T : ℝ) (x y : Site L) : gamma N g T x y ≤ rho L N := by
  have h := norm_sq_nonneg (vector N g T x - vector N g T y)
  simp only [sub_dotProduct, dotProduct_sub, vector_pair, ← gamma_gram,
    gamma_symm N g T y x] at h
  linarith

theorem gamma_lower (N : ℕ) (g T : ℝ) (x y : Site L) :
    (2 * q L N g T - 1) * rho L N ≤ gamma N g T x y := by
  have h := norm_sq_nonneg (vector N g T x + vector N g T y - (2:ℝ) • mean L N g T)
  simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, vector_pair, dotProduct_comm (mean L N g T) (vector _ _ _ _),
    mean_pair, mean_sq, ← gamma_gram, gamma_symm N g T y x] at h
  linarith

theorem gamma_three_fifths {g T : ℝ} (hq : 4 / 5 ≤ q L N g T) (x y : Site L) :
    3 * rho L N / 5 ≤ gamma N g T x y := by
  have hr : 0 ≤ rho L N := div_nonneg (by positivity) (volume_pos _).le
  nlinarith only [mul_nonneg (sub_nonneg.mpr hq) hr, gamma_lower N g T x y]

theorem q_bounds (L : ℕ) {N : ℕ} (hN : 0 < N) (g T : ℝ) : q L N g T ∈ Set.Icc (0:ℝ) 1 := by
  have h := norm_sq_nonneg (mean L N g T)
  have h' := norm_sq_nonneg (vector N g T (0 : Site L) - mean L N g T)
  rw [mean_sq] at h
  simp only [sub_dotProduct, dotProduct_sub, vector_pair, mean_pair, mean_sq,
    dotProduct_comm (mean L N g T) (vector _ _ _ _)] at h'
  constructor
  · exact nonneg_of_mul_nonneg_right h (rho_pos L hN)
  · apply le_of_mul_le_mul_left _ (rho_pos L hN)
    linarith

theorem q_constant_mode (L N : ℕ) (g T : ℝ) :
    let u : Site L → ℝ := fun _ => (Real.sqrt (volume L))⁻¹
    u ⬝ᵥ u = 1 ∧ q L N g T =
      (u ⬝ᵥ (Matrix.of (gamma N g T)) *ᵥ u) / N := by
  dsimp only
  have hv := volume_pos L
  constructor
  · simp only [dotProduct, sum_const, card_univ, nsmul_eq_mul, ← mul_inv,
      Real.mul_self_sqrt hv.le]
    exact mul_inv_cancel₀ hv.ne'
  · rw [q, ← div_div]
    congr 1
    simp only [dotProduct, Matrix.mulVec, of_apply, mul_sum, sum_div]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [← mul_assoc, mul_comm _ (gamma N g T x y), mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hv.le, div_eq_mul_inv]

theorem dia_avg (L N : ℕ) (g T : ℝ) (j : Axis) :
    avg g T (dia L N j) = 2 * volume L * gamma N g T 0 (step L j) := by
  have he : avg g T (forward L N j) = volume L * gamma N g T 0 (step L j) := by
    unfold forward
    rw [avg_sum]
    have hs (x : Site L) : avg g T (hop N x (x + step L j)) = gamma N g T 0 (step L j) := by
      simpa only [gamma, zero_add, add_comm (step L j)] using gamma_translate N g T x 0 (step L j)
    simp only [hs, sum_const, card_univ, nsmul_eq_mul, volume]
  rw [dia, avg_add, avg_transpose, he]
  ring

theorem dia_le (L N : ℕ) (g T : ℝ) (j : Axis) : avg g T (dia L N j) ≤ 2 * N := by
  rw [dia_avg, mul_assoc]
  have hv := volume_pos L
  have h := mul_le_mul_of_nonneg_left (gamma_le N g T 0 (step L j)) hv.le
  rw [rho, mul_div_cancel₀ _ hv.ne'] at h
  exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem drude_le (L N : ℕ) (g : ℝ) {T : ℝ} (hT : 0 ≤ T) (j : Axis) :
    drude L N g T j ≤ 2 * rho L N := by
  unfold drude rho
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (volume_pos _).le
  exact (sub_le_self _ (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    line_nonneg _ hT _ _ _)).trans (dia_le L N g T j)

end BH

end

/-!
## Complete condensation and absence of optical transitions in the ideal ground state
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

theorem constant_ground_energy {i : Fock L N}
    (hi : ∀ k, energies L N 0 i ≤ energies L N 0 k) : energies L N 0 i = -(6 * N) := by
  apply le_antisymm
  · let w := (B L N)ᵀ *ᵥ (fun _ => (1 : ℝ))
    have hw : B L N *ᵥ w = fun _ => (1 : ℝ) :=
      projection_fixes (f := fun _ => 1) (by intros; rfl)
    have hw' : 0 < w ⬝ᵥ w := by
      rw [← B_pair, hw, dotProduct]
      exact sum_pos (fun _ _ => by norm_num) univ_nonempty
    apply le_of_mul_le_mul_right _ hw'
    apply (min_energy hi w).trans
    simp only [energy_form, hw, zero_mul, sum_const_zero, grad, sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_sub, neg_mul, le_refl]
  · have h := kinetic_floor (show (0 : ℝ) ≤ 0 from le_rfl) (mode 0 i)
    rwa [mode_eigen, dotProduct_smul, smul_eq_mul, mode_unit, mul_one, mul_one] at h

theorem constant_ground {i : Fock L N} (hi : ∀ k, energies L N 0 i ≤ energies L N 0 k)
    (X Y : Labels L N) : (B L N *ᵥ mode 0 i) X = (B L N *ᵥ mode 0 i) Y := by
  have he := energy_form 0 (mode 0 i)
  rw [mode_eigen, dotProduct_smul, smul_eq_mul, constant_ground_energy hi, neg_mul] at he
  simp only [zero_mul, sum_const_zero, zero_sub] at he
  have h0 : ∑ j, grad (B L N *ᵥ mode 0 i) j = 0 := by linarith
  have hz := (sum_eq_zero_iff_of_nonneg (fun j _ => grad_nonneg _ _)).mp h0
  refine reach_closed (fun Z => (B L N *ᵥ mode 0 i) Z = (B L N *ᵥ mode 0 i) Y) Y rfl ?_ X
  intro Z hZ a j
  exact ((grad_zero_iff _ _).mp (hz j (mem_univ _)) a Z).trans hZ

theorem free_gamma (N : ℕ) (x y : Site L) : gamma N 0 0 x y = rho L N := by
  obtain ⟨i,hi,-⟩ := unique_ground L N 0
  rw [← gamma_diag N 0 0 x, gamma, gamma, avg_ground hi, avg_ground hi]
  apply mul_left_cancel₀ (volume_pos L).ne'
  rw [hop_pair, hop_pair]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    congrArg (_ * ·) (constant_ground hi _ _)

theorem free_q (L : ℕ) (hN : 0 < N) : q L N 0 0 = 1 := by
  have h := gamma_rowsum N 0 0 (0 : Site L)
  simp only [free_gamma, sum_const, card_univ, nsmul_eq_mul, rho] at h
  change volume L * ((N : ℝ) / volume L) = _ at h
  rw [mul_div_cancel₀ _ (volume_pos L).ne'] at h
  apply mul_right_cancel₀ (by positivity : (N : ℝ) ≠ 0)
  exact h.symm.trans (one_mul _).symm

theorem skew_free {i : Fock L N} (hi : ∀ k, energies L N 0 i ≤ energies L N 0 k)
    (j : Axis) : skew L N j *ᵥ mode 0 i = 0 := by
  apply B_injective
  funext X
  rw [B_skew, mulVec_zero]
  exact sum_eq_zero fun a _ => sub_eq_zero.mpr (constant_ground hi _ _)

theorem skew_transpose (L N : ℕ) (j : Axis) : (skew L N j)ᵀ = -skew L N j := by
  rw [skew, transpose_sub, transpose_transpose, neg_sub]

theorem skew_pair (j : Axis) (v w : Fock L N → ℝ) :
    v ⬝ᵥ skew L N j *ᵥ w = -(w ⬝ᵥ skew L N j *ᵥ v) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, skew_transpose, neg_mulVec,
    neg_dotProduct, dotProduct_comm]

theorem free_line (L N : ℕ) (j : Axis) (k l : Fock L N) :
    line (energies L N 0) 0 ((modes L N 0)ᵀ * skew L N j * modes L N 0) k l = 0 := by
  obtain ⟨i,hi,-⟩ := unique_ground L N 0
  rw [line, sandwich_entry, prob_ground hi, prob_ground hi]
  change (if _ then (0 : ℝ) else _ * (mode 0 k ⬝ᵥ skew L N j *ᵥ mode 0 l)^2) = 0
  by_cases hk : k = i
  · subst k
    rw [skew_pair, skew_free hi]
    simp
  by_cases hl : l = i
  · subst l
    rw [skew_free hi]
    simp
  simp [hk,hl]

theorem free_drude (L N : ℕ) (j : Axis) : drude L N 0 0 j = 2 * rho L N := by
  simp only [drude, dia_avg, free_gamma, free_line, sum_const_zero, sub_zero]
  have hv := volume_pos L
  field_simp

end BH

end

/-!
## Matrix exponential derivative and the two cases of the divided difference
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

open NormedSpace intervalIntegral
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Mat (ι : Type) := Matrix ι ι ℂ

@[fun_prop] theorem exp_mat_continuous (ι : Type) [Fintype ι] [DecidableEq ι] :
    Continuous (exp : Mat ι → Mat ι) :=
  (show Differentiable ℂ (exp : Mat ι → Mat ι) from fun _ =>
    (exp_analytic _).differentiableAt).continuous

def bridge (A B C : Mat ι) (s : ℝ) : Mat ι :=
  exp (s • A) * B * exp ((1 - s) • C)

def integralOp (A B C : Mat ι) : Mat ι := ∫ s in (0:ℝ)..1, bridge A B C s

theorem bridge_continuous (A B C : Mat ι) : Continuous (bridge A B C) := by
  unfold bridge
  fun_prop

theorem integralOp_continuous (ι : Type) [Fintype ι] [DecidableEq ι] :
    Continuous (fun w : Mat ι × Mat ι × Mat ι => integralOp w.1 w.2.1 w.2.2) := by
  apply continuous_parametric_intervalIntegral_of_continuous
    (f := fun w : Mat ι × Mat ι × Mat ι => bridge w.1 w.2.1 w.2.2) _ continuous_const
  unfold Function.uncurry bridge
  fun_prop

theorem bridge_hasDerivAt (A B C : Mat ι) (s : ℝ) :
    HasDerivAt (bridge A B C) (bridge A (A * B - B * C) C s) s := by
  have h := ((hasDerivAt_exp_smul_const A s).mul_const B).fun_mul
    ((hasDerivAt_exp_smul_const' C (1-s)).scomp s ((hasDerivAt_id' s).const_sub 1))
  unfold bridge
  simpa only [Function.comp_def, neg_smul, one_smul, mul_neg, neg_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, sub_eq_add_neg] using! h

theorem integralOp_eval (A B C : Mat ι) :
    integralOp A (A*B - B*C) C = exp A * B - B * exp C := by
  have h := integral_eq_sub_of_hasDerivAt (fun s _ => bridge_hasDerivAt A B C s)
    ((bridge_continuous A (A*B - B*C) C).intervalIntegrable (0:ℝ) 1)
  simpa only [integralOp, bridge, sub_self, sub_zero, one_smul, zero_smul, exp_zero,
    mul_one, one_mul] using! h

theorem integralOp_scale (A B C : Mat ι) (t : ℝ) :
    integralOp A (t • B) C = t • integralOp A B C := by
  simp only [integralOp, bridge, Matrix.mul_smul, Matrix.smul_mul, integral_smul]

theorem integralOp_sub (A C : Mat ι) :
    integralOp A (A - C) C = exp A - exp C := by
  simpa only [mul_one, one_mul] using integralOp_eval A 1 C

theorem mat_exp_derivative {Q : ℝ → Mat ι} {P : Mat ι} {a : ℝ} (h : HasDerivAt Q P a) :
    HasDerivAt (fun x => exp (Q x)) (integralOp (Q a) P (Q a)) a := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  have hc := h.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {a}ᶜ))
  have ht := (integralOp_continuous ι).continuousAt.tendsto.comp
    (hc.prodMk_nhds ((hasDerivAt_iff_tendsto_slope.mp h).prodMk_nhds
      (tendsto_const_nhds (x := Q a))))
  refine ht.congr' ?_
  filter_upwards with x
  simp only [Function.comp_apply, slope, vsub_eq_sub, integralOp_scale, integralOp_sub]

theorem entry_integralOp (A B C : Mat ι) (i k : ι) :
    integralOp A B C i k = ∫ s in (0:ℝ)..1, bridge A B C s i k :=
  ((Matrix.entryLinearMap ℝ ℂ i k : Mat ι →ₗ[ℝ] ℂ).toContinuousLinearMap.intervalIntegral_comp_comm
    ((bridge_continuous A B C).intervalIntegrable (0:ℝ) 1)).symm

theorem trace_integralOp (A B : Mat ι) : (integralOp A B A).trace = (exp A * B).trace := by
  have he (s : ℝ) : (bridge A B A s).trace = (exp A * B).trace := by
    have h : Commute ((1-s) • A) (s • A) := ((Commute.refl A).smul_left _).smul_right _
    rw [bridge, trace_mul_cycle, ← Matrix.exp_add_of_commute _ _ h, ← add_smul,
      sub_add_cancel, one_smul]
  have ht := (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap.intervalIntegral_comp_comm
    (μ := MeasureTheory.volume) ((bridge_continuous A B A).intervalIntegrable (0:ℝ) 1)
  change (∫ s in (0:ℝ)..1, (bridge A B A s).trace) = (integralOp A B A).trace at ht
  simp only [← ht, he, integral_const, sub_zero, one_smul]

omit [DecidableEq ι] in
theorem tr_deriv {Q : ℝ → Mat ι} {P : Mat ι} {a : ℝ} (h : HasDerivAt Q P a) :
    HasDerivAt (fun x => (Q x).trace) P.trace a :=
  (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt a h

theorem tr_exp_deriv {Q : ℝ → Mat ι} {P : Mat ι} {a : ℝ} (h : HasDerivAt Q P a) :
    HasDerivAt (fun x => (exp (Q x)).trace) (exp (Q a) * P).trace a := by
  have he := tr_deriv (mat_exp_derivative h)
  rw [trace_integralOp] at he
  exact he

theorem real_deriv {f : ℝ → ℂ} {b : ℂ} {x : ℝ} (h : HasDerivAt f b x) :
    HasDerivAt (fun y => (f y).re) b.re x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h

theorem bridge_diagonal (E : ι → ℂ) (B : Mat ι) (s : ℝ) (i k : ι) :
    bridge (diagonal E) B (diagonal E) s i k =
      Complex.exp (s * E i + (1 - (s:ℂ)) * E k) * B i k := by
  rw [bridge, ← diagonal_smul, ← diagonal_smul, exp_diagonal, exp_diagonal, mul_diagonal,
    diagonal_mul, Pi.coe_exp, Pi.coe_exp, Pi.smul_apply, Pi.smul_apply,
    Complex.real_smul, Complex.real_smul, Complex.exp_add, Complex.exp_eq_exp_ℂ,
    Complex.ofReal_sub, Complex.ofReal_one]
  ring

theorem integralOp_diag_same (E : ι → ℂ) (B : Mat ι) {i k : ι} (he : E i = E k) :
    integralOp (diagonal E) B (diagonal E) i k = Complex.exp (E i) * B i k := by
  have hc (s : ℝ) : (s : ℂ) * E i + (1 - (s : ℂ)) * E k = E i := by rw [he]; ring
  simp only [entry_integralOp, bridge_diagonal, hc, integral_const, sub_zero, one_smul]

theorem integralOp_diag_diff (E : ι → ℂ) (B : Mat ι) (i k : ι) :
    (E i - E k) * integralOp (diagonal E) B (diagonal E) i k =
      (Complex.exp (E i) - Complex.exp (E k)) * B i k := by
  have he := integralOp_eval (diagonal E) B (diagonal E)
  have ha := congrArg (fun M : Mat ι => M i k) he
  simp only [entry_integralOp, bridge_diagonal, Matrix.sub_apply, diagonal_mul, mul_diagonal,
    exp_diagonal, Pi.coe_exp, ← Complex.exp_eq_exp_ℂ] at ha
  rw [entry_integralOp, ← integral_const_mul]
  simp only [bridge_diagonal]
  have hf (s : ℝ) : (E i - E k) * (Complex.exp (s * E i + (1 - (s:ℂ)) * E k) * B i k) =
      Complex.exp (s * E i + (1 - (s:ℂ)) * E k) * (E i * B i k - B i k * E k) := by ring
  simp_rw [hf, ha]
  ring

end BH

end

/-!
## Peierls family in an energy basis and invariance of the canonical free energy
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

open NormedSpace intervalIntegral
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev complexify (A : Matrix ι ι ℝ) : Mat ι := A.map Complex.ofReal

def pert (E : ι → ℝ) (D J : Matrix ι ι ℝ) (a : ℝ) : Mat ι :=
  diagonal (fun i => (E i : ℂ)) + ((1 - Real.cos a : ℝ) : ℂ) • complexify D +
    ((Real.sin a : ℂ) * Complex.I) • complexify J

def velocity (D J : Matrix ι ι ℝ) (a : ℝ) : Mat ι :=
  (Real.sin a : ℂ) • complexify D + ((Real.cos a : ℂ) * Complex.I) • complexify J

omit [Fintype ι] in
theorem pert_zero (E : ι → ℝ) (D J : Matrix ι ι ℝ) :
    pert E D J 0 = diagonal (fun i => (E i : ℂ)) := by simp [pert]

omit [Fintype ι] [DecidableEq ι] in
theorem velocity_zero (D J : Matrix ι ι ℝ) :
    velocity D J 0 = Complex.I • complexify J := by simp [velocity]

theorem pert_deriv (E : ι → ℝ) (D J : Matrix ι ι ℝ) (a : ℝ) :
    HasDerivAt (pert E D J) (velocity D J a) a := by
  have he := (((Real.hasDerivAt_cos a).const_sub 1).ofReal_comp.smul_const (complexify D)).const_add
    (diagonal (fun i => (E i : ℂ)))
  simpa only [pert, velocity, neg_neg, Pi.add_def] using!
    he.add (((Real.hasDerivAt_sin a).ofReal_comp.mul_const Complex.I).smul_const (complexify J))

theorem velocity_deriv (D J : Matrix ι ι ℝ) :
    HasDerivAt (velocity D J) (complexify D) 0 := by
  have he := ((Real.hasDerivAt_sin 0).ofReal_comp.smul_const (complexify D)).add
    (((Real.hasDerivAt_cos 0).ofReal_comp.mul_const Complex.I).smul_const (complexify J))
  simpa only [velocity, Real.sin_zero, Real.cos_zero, neg_zero, Complex.ofReal_zero,
    Complex.ofReal_one, zero_mul, zero_smul, one_smul, add_zero, Pi.add_def] using! he

omit [Fintype ι] [DecidableEq ι] in
theorem complexify_star (D : Matrix ι ι ℝ) : (complexify D)ᴴ = complexify Dᵀ := by
  ext i k
  simp [complexify]

omit [DecidableEq ι] in
theorem complexify_mul (D J : Matrix ι ι ℝ) :
    complexify (D * J) = complexify D * complexify J :=
  Matrix.map_mul (f := Complex.ofRealHom)

omit [Fintype ι] in
theorem complexify_one : complexify (1 : Matrix ι ι ℝ) = 1 :=
  Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one

omit [Fintype ι] [DecidableEq ι] in
theorem complexify_neg (D : Matrix ι ι ℝ) : complexify (-D) = -complexify D := by
  ext i k
  simp [complexify]

omit [Fintype ι] in
theorem pert_hermitian (E : ι → ℝ) {D J : Matrix ι ι ℝ}
    (hD : Dᵀ = D) (hJ : Jᵀ = -J) (a : ℝ) :
    (pert E D J a).IsHermitian := by
  have hd : (diagonal fun i => (E i : ℂ)).IsHermitian :=
    isHermitian_diagonal_iff.mpr (fun i => by simp [IsSelfAdjoint])
  simp only [IsHermitian, pert, conjTranspose_add, hd.eq, conjTranspose_smul,
    complexify_star, hD, hJ, complexify_neg, Complex.star_def, Complex.conj_ofReal,
    map_mul, Complex.conj_I, mul_neg, neg_smul, smul_neg, neg_neg]

omit [DecidableEq ι] in
theorem adjoint_swap (U : Mat ι) (x y : ι → ℂ) :
    star (U *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ Uᴴ *ᵥ y := by
  simp only [dotProduct, Pi.star_apply, Matrix.mulVec, conjTranspose_apply,
    star_sum, star_mul, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem bottom_conj (U : Mat ι) (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1) (A : Mat ι) :
    bottom (Uᴴ * A * U) = bottom A := by
  unfold bottom
  congr 1
  ext e
  constructor
  · rintro ⟨v,hv',he⟩
    refine ⟨U *ᵥ v,?_,?_⟩
    · rwa [adjoint_swap, mulVec_mulVec, hu, one_mulVec]
    · rwa [adjoint_swap, mulVec_mulVec, mulVec_mulVec]
  · rintro ⟨v,hv',he⟩
    refine ⟨Uᴴ *ᵥ v,?_,?_⟩
    · rwa [adjoint_swap, conjTranspose_conjTranspose, mulVec_mulVec, hv, one_mulVec]
    · rw [adjoint_swap, conjTranspose_conjTranspose, mulVec_mulVec, mulVec_mulVec,
        ← Matrix.mul_assoc U, ← Matrix.mul_assoc U, hv, one_mul,
        Matrix.mul_assoc, hv, mul_one]
      exact he

theorem free_conj (U : Mat ι) (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1) (T : ℝ) (A : Mat ι) :
    free T (Uᴴ * A * U) = free T A := by
  unfold free
  split
  · exact bottom_conj U hu hv A
  · have hi : IsUnit Uᴴ := ⟨⟨Uᴴ,U,hu,hv⟩,rfl⟩
    have he : Uᴴ⁻¹ = U := inv_eq_left_inv hv
    have hc := Matrix.exp_conj _ ((-(T : ℂ))⁻¹ • A) hi
    rw [he] at hc
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, hc,
      trace_mul_cycle, hv, one_mul]

theorem pert_expansion (U H D J : Matrix ι ι ℝ) (E : ι → ℝ)
    (hH : Uᵀ * H * U = diagonal E) (a : ℝ) :
    (complexify U)ᴴ * (complexify H + ((1 - Real.cos a : ℝ) : ℂ) • complexify D +
      ((Real.sin a : ℂ) * Complex.I) • complexify J) * complexify U =
      pert E (Uᵀ * D * U) (Uᵀ * J * U) a := by
  simp only [complexify_star, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← complexify_mul, hH, pert]
  rw [show complexify (diagonal E) = diagonal (fun i => (E i : ℂ)) from
    Matrix.diagonal_map Complex.ofReal_zero]

end BH

end

/-!
## Thermal free energy and the static Kubo formula at nonzero temperature
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

open NormedSpace intervalIntegral
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Static spectral loss, including the equal-energy contribution at positive T. -/
def staticLine (E : ι → ℝ) (T : ℝ) (J : Matrix ι ι ℝ) (i k : ι) : ℝ :=
  line E T J i k + if E i = E k then prob E T i / T * (J i k)^2 else 0

def exponent (E : ι → ℝ) (T : ℝ) (i : ι) : ℂ := ↑(-E i / T)

def thermalMatrix (E : ι → ℝ) (T : ℝ) (D J : Matrix ι ι ℝ) (a : ℝ) : Mat ι :=
  (-(T : ℂ))⁻¹ • pert E D J a

theorem thermal_deriv (E : ι → ℝ) (T : ℝ) (D J : Matrix ι ι ℝ) (a : ℝ) :
    HasDerivAt (thermalMatrix E T D J) ((-(T : ℂ))⁻¹ • velocity D J a) a :=
  (pert_deriv E D J a).const_smul ((-(T : ℂ))⁻¹)

omit [Fintype ι] in
theorem thermal_zero (E : ι → ℝ) (T : ℝ) (D J : Matrix ι ι ℝ) :
    thermalMatrix E T D J 0 = diagonal (exponent E T) := by
  rw [thermalMatrix, pert_zero, ← diagonal_smul]
  congr 1
  funext i
  rw [Pi.smul_apply, smul_eq_mul, exponent, Complex.ofReal_div, Complex.ofReal_neg, inv_neg]
  ring

omit [DecidableEq ι] in
theorem exponent_exp (E : ι → ℝ) {T : ℝ} (hT : 0 < T) (i : ι) :
    Complex.exp (exponent E T i) = factor E T i := by
  rw [exponent, ← Complex.ofReal_exp, factor, ite_eq_right hT.ne']

theorem exp_thermal_zero (E : ι → ℝ) {T : ℝ} (hT : 0 < T) (D J : Matrix ι ι ℝ) :
    exp (thermalMatrix E T D J 0) = diagonal (fun i => (factor E T i : ℂ)) := by
  rw [thermal_zero, exp_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, exponent_exp _ hT]

omit [Fintype ι] [DecidableEq ι] in
theorem diag_skew {J : Matrix ι ι ℝ} (hj : Jᵀ = -J) (i : ι) : J i i = 0 := by
  have he := congrArg (fun M : Matrix ι ι ℝ => M i i) hj
  simp only [transpose_apply, Matrix.neg_apply] at he
  linarith

theorem tr_velocity_zero (E : ι → ℝ) {T : ℝ} (hT : 0 < T) (D : Matrix ι ι ℝ)
    {J : Matrix ι ι ℝ} (hj : Jᵀ = -J) :
    (exp (thermalMatrix E T D J 0) * velocity D J 0).trace = 0 := by
  rw [exp_thermal_zero _ hT, velocity_zero]
  simp [Matrix.trace, diagonal_mul, complexify, diag_skew hj]

theorem tr_dia_zero (E : ι → ℝ) {T : ℝ} (hT : 0 < T) (D J : Matrix ι ι ℝ) :
    (exp (thermalMatrix E T D J 0) * complexify D).trace.re = ∑ i, factor E T i * D i i := by
  rw [exp_thermal_zero _ hT]
  simp [Matrix.trace, diagonal_mul, complexify, Complex.re_sum]

theorem tr_thermal_zero (E : ι → ℝ) {T : ℝ} (hT : 0 < T) (D J : Matrix ι ι ℝ) :
    (exp (thermalMatrix E T D J 0)).trace.re = ∑ i, factor E T i := by
  rw [exp_thermal_zero _ hT, trace_diagonal, Complex.re_sum]
  simp only [Complex.ofReal_re]

omit [Fintype ι] [DecidableEq ι] in
theorem current_pair {J : Matrix ι ι ℝ} (hj : Jᵀ = -J) (i k : ι) :
    (Complex.I • complexify J) i k * (Complex.I • complexify J) k i = ((J i k)^2 : ℝ) := by
  have he : J k i = -J i k := congrArg (fun M : Matrix ι ι ℝ => M i k) hj
  simp only [Matrix.smul_apply, complexify, Matrix.map_apply, smul_eq_mul, he, Complex.ofReal_neg,
    Complex.ofReal_pow]
  rw [mul_mul_mul_comm, Complex.I_mul_I]
  ring

def divided (E : ι → ℝ) (T : ℝ) (i k : ι) : ℝ :=
  if E i = E k then factor E T i / T else
    (factor E T i - factor E T k) / (E k - E i)

omit [DecidableEq ι] in
theorem divided_line [Nonempty ι] (E : ι → ℝ) (T : ℝ) (J : Matrix ι ι ℝ) (i k : ι) :
    divided E T i k * (J i k)^2 = (∑ a, factor E T a) * staticLine E T J i k := by
  have hz := Z_pos E T
  by_cases he : E i = E k
  · simp only [divided, staticLine, line, ite_eq_left he, zero_add, prob]
    rw [← mul_assoc, ← mul_div_assoc, mul_div_cancel₀ _ hz.ne']
  · simp only [divided, staticLine, line, ite_eq_right he, add_zero, prob]
    rw [← mul_assoc, ← mul_div_assoc, mul_sub, mul_div_cancel₀ _ hz.ne', mul_div_cancel₀ _ hz.ne']

theorem thermal_op_entry (E : ι → ℝ) {T : ℝ} (hT : 0 < T) (W : Mat ι) (i k : ι) :
    integralOp (diagonal (exponent E T)) ((-(T : ℂ))⁻¹ • W)
      (diagonal (exponent E T)) i k = -(divided E T i k : ℂ) * W i k := by
  by_cases he : E i = E k
  · rw [integralOp_diag_same _ _ (show exponent E T i = exponent E T k by simp [exponent,he]),
      exponent_exp _ hT, Matrix.smul_apply, smul_eq_mul, divided, ite_eq_left he, Complex.ofReal_div,
      inv_neg]
    ring
  have hd : exponent E T i - exponent E T k = ((E k - E i : ℝ) : ℂ) / T := by
    simp only [exponent, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_sub]
    ring
  have hz : (E k : ℂ) - E i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm he)
  have ht : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  apply mul_left_cancel₀ (show exponent E T i - exponent E T k ≠ 0 by
    rw [hd, Complex.ofReal_sub]; exact div_ne_zero hz ht)
  rw [integralOp_diag_diff, exponent_exp _ hT, exponent_exp _ hT, Matrix.smul_apply, smul_eq_mul,
    divided, ite_eq_right he, hd, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_sub, inv_neg]
  field_simp

theorem tr_static [Nonempty ι] (E : ι → ℝ) {T : ℝ} (hT : 0 < T) (D : Matrix ι ι ℝ)
    {J : Matrix ι ι ℝ} (hj : Jᵀ = -J) :
    (integralOp (thermalMatrix E T D J 0) ((-(T : ℂ))⁻¹ • velocity D J 0)
      (thermalMatrix E T D J 0) * velocity D J 0).trace.re =
      -(∑ i, factor E T i) * ∑ i, ∑ k, staticLine E T J i k := by
  simp only [thermal_zero, velocity_zero, Matrix.trace, diag_apply, Matrix.mul_apply,
    Complex.re_sum, thermal_op_entry _ hT, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  rw [mul_assoc, current_pair hj, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re,
    neg_mul, neg_mul, divided_line]

def partition (E : ι → ℝ) (T : ℝ) (D J : Matrix ι ι ℝ) (a : ℝ) : ℝ :=
  (exp (thermalMatrix E T D J a)).trace.re

def numerator (E : ι → ℝ) (T : ℝ) (D J : Matrix ι ι ℝ) (a : ℝ) : ℝ :=
  (exp (thermalMatrix E T D J a) * velocity D J a).trace.re

def curvature (E : ι → ℝ) (T : ℝ) (D J : Matrix ι ι ℝ) : ℝ :=
  (∑ i, prob E T i * D i i) - ∑ i, ∑ k, staticLine E T J i k

theorem partition_deriv (E : ι → ℝ) (T : ℝ) (D J : Matrix ι ι ℝ) (a : ℝ) :
    HasDerivAt (partition E T D J) (-T⁻¹ * numerator E T D J a) a := by
  have h := real_deriv (tr_exp_deriv (thermal_deriv E T D J a))
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, inv_neg, ← Complex.ofReal_inv, ← Complex.ofReal_neg,
    Complex.re_ofReal_mul] at h
  exact h

theorem free_deriv (E : ι → ℝ) {T : ℝ} (hT : 0 < T) (D J : Matrix ι ι ℝ)
    {a : ℝ} (ha : partition E T D J a ≠ 0) :
    HasDerivAt (fun x => free T (pert E D J x))
      (numerator E T D J a / partition E T D J a) a := by
  have h := ((partition_deriv E T D J a).log ha).const_mul (-T)
  rw [← mul_div_assoc, ← mul_assoc, neg_mul_neg, mul_inv_cancel₀ hT.ne', one_mul] at h
  simpa only [free, ite_eq_right hT.ne', partition, thermalMatrix] using! h

theorem numerator_deriv [Nonempty ι] (E : ι → ℝ) {T : ℝ} (hT : 0 < T) (D : Matrix ι ι ℝ)
    {J : Matrix ι ι ℝ} (hj : Jᵀ = -J) :
    HasDerivAt (numerator E T D J) (partition E T D J 0 * curvature E T D J) 0 := by
  have h := real_deriv (tr_deriv
    ((mat_exp_derivative (thermal_deriv E T D J 0)).fun_mul (velocity_deriv D J)))
  rw [trace_add, Complex.add_re, tr_static E hT D hj, tr_dia_zero E hT] at h
  have he : partition E T D J 0 * curvature E T D J =
      -(∑ i, factor E T i) * (∑ i, ∑ k, staticLine E T J i k) + ∑ i, factor E T i * D i i := by
    rw [partition, tr_thermal_zero E hT, curvature, mul_sub, mul_sum, sub_eq_neg_add, neg_mul]
    congr 1
    exact sum_congr rfl fun _ _ => by
      rw [← mul_assoc, prob, mul_div_cancel₀ _ (Z_pos E T).ne']
  rw [he]
  exact h

theorem thermal_curvature [Nonempty ι] (E : ι → ℝ) {T : ℝ} (hT : 0 < T)
    (D : Matrix ι ι ℝ) {J : Matrix ι ι ℝ} (hj : Jᵀ = -J) :
    HasDerivAt (fun x => free T (pert E D J x)) 0 0 ∧
    HasDerivAt (deriv fun x => free T (pert E D J x)) (curvature E T D J) 0 := by
  have hp : 0 < partition E T D J 0 := by
    rw [partition, tr_thermal_zero _ hT]
    exact Z_pos E T
  have hn : numerator E T D J 0 = 0 := by rw [numerator, tr_velocity_zero E hT D hj, Complex.zero_re]
  constructor
  · simpa only [hn,zero_div] using free_deriv E hT D J hp.ne'
  have hZ := partition_deriv E T D J 0
  have h := (numerator_deriv E hT D hj).div hZ hp.ne'
  rw [hn, zero_mul, sub_zero, show partition E T D J 0 * curvature E T D J *
      partition E T D J 0 / partition E T D J 0 ^ 2 = curvature E T D J by field_simp] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [hZ.continuousAt.eventually_ne hp.ne'] with x hx
  exact (free_deriv E hT D J hx).deriv

end BH

end

/-!
## Simple lowest level via a rank-one lift and the resolvent identity
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

open NormedSpace intervalIntegral
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem vec_norm_sq (v : ι → ℂ) : star v ⬝ᵥ v = ↑(∑ i, ‖v i‖^2) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
    Complex.ofReal_sum, Complex.ofReal_pow]

omit [DecidableEq ι] in
theorem vec_unit_iff (v : EuclideanSpace ℂ ι) :
    star v.ofLp ⬝ᵥ v.ofLp = 1 ↔ v ∈ Metric.sphere (0 : EuclideanSpace ℂ ι) 1 := by
  rw [vec_norm_sq, ← EuclideanSpace.norm_sq_eq, Complex.ofReal_eq_one, Metric.mem_sphere,
    dist_zero_right]
  constructor
  · intro h
    nlinarith [norm_nonneg v]
  · intro h
    rw [h, one_pow]

omit [DecidableEq ι] in
theorem bottom_continuous (ι : Type) [Fintype ι] :
    Continuous (bottom : Mat ι → ℝ) := by
  let K := Metric.sphere (0 : EuclideanSpace ℂ ι) 1
  let f := fun (A : Mat ι) (v : EuclideanSpace ℂ ι) => (star v.ofLp ⬝ᵥ A *ᵥ v.ofLp).re
  have he : bottom = fun A : Mat ι => sInf (f A '' K) := by
    funext A
    unfold bottom
    congr 1
    ext e
    constructor
    · rintro ⟨v,hv,he⟩
      exact ⟨WithLp.toLp 2 v, (vec_unit_iff _).mp hv, he.symm⟩
    · rintro ⟨v,hv,rfl⟩
      exact ⟨v.ofLp, (vec_unit_iff v).mpr hv, rfl⟩
  rw [he]
  apply (isCompact_sphere _ _).continuous_sInf
  have hv : Continuous (fun w : Mat ι × EuclideanSpace ℂ ι => w.2.ofLp) :=
    (PiLp.continuous_ofLp _ _).comp continuous_snd
  exact Complex.continuous_re.comp (hv.star.dotProduct (continuous_fst.matrix_mulVec hv))

theorem bottom_diagonal (E : ι → ℝ) {i : ι} (hi : ∀ k, E i ≤ E k) :
    bottom (diagonal fun k => (E k : ℂ)) = E i := by
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨Pi.single i 1, ?_, ?_⟩
    · simp
    · simp [dotProduct, mulVec_diagonal, Pi.single_apply]
  · rintro e ⟨v,hv,rfl⟩
    rw [vec_norm_sq, Complex.ofReal_eq_one] at hv
    calc
      E i = ∑ k, E i * ‖v k‖^2 := by rw [← mul_sum, hv, mul_one]
      _ ≤ ∑ k, E k * ‖v k‖^2 := sum_le_sum (fun k _ =>
        mul_le_mul_of_nonneg_right (hi k) (sq_nonneg _))
      _ = _ := by
        rw [dotProduct, Complex.re_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [mulVec_diagonal, Pi.star_apply, Complex.star_def, mul_left_comm, Complex.conj_mul',
          ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem bottom_eigen [Nonempty ι] {A : Mat ι} (hA : A.IsHermitian) :
    ∃ v : ι → ℂ, star v ⬝ᵥ v = 1 ∧ A *ᵥ v = (bottom A : ℂ) • v := by
  obtain ⟨i,hi⟩ := minimum_exists hA.eigenvalues
  let U : Mat ι := hA.eigenvectorUnitary
  have hu : Uᴴ * U = 1 := hA.eigenvectorUnitary.property.1
  have hv : U * Uᴴ = 1 := hA.eigenvectorUnitary.property.2
  have he : Uᴴ * A * U = diagonal (fun k => (hA.eigenvalues k : ℂ)) := by
    have hs : A = U * diagonal (fun k => (hA.eigenvalues k : ℂ)) * Uᴴ := hA.spectral_theorem
    conv_lhs => rw [hs]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, one_mul, Matrix.mul_assoc, hu, mul_one]
  rw [← bottom_conj U hu hv A, he, bottom_diagonal _ hi]
  refine ⟨(hA.eigenvectorBasis i).ofLp, (vec_unit_iff _).mpr ?_, ?_⟩
  · rw [Metric.mem_sphere, dist_zero_right]
    exact hA.eigenvectorBasis.orthonormal.1 i
  · simpa only [Complex.coe_smul] using hA.mulVec_eigenvectorBasis i

/-- Shift the bottom level to zero and lift the i-th coordinate by one. -/
def lifted (A : Mat ι) (i : ι) : Mat ι :=
  A - (bottom A : ℂ) • (1 : Mat ι) + Matrix.single i i 1

def pin (A : Mat ι) (i : ι) : Mat ι := (lifted A i)⁻¹

theorem lifted_continuous (i : ι) : Continuous (fun A : Mat ι => lifted A i) := by
  have hc := bottom_continuous ι
  unfold lifted
  fun_prop

theorem pin_continuous {A : Mat ι} {i : ι} (hu : IsUnit (lifted A i).det) :
    ContinuousAt (fun M : Mat ι => pin M i) A := by
  refine ContinuousAt.comp (f := fun M : Mat ι => lifted M i) (g := Inv.inv)
    (continuousAt_matrix_inv (lifted A i) ?_) (lifted_continuous i).continuousAt
  simp only [show (Ring.inverse : ℂ → ℂ) = (·⁻¹) by funext z; exact Ring.inverse_eq_inv z]
  exact continuousAt_inv₀ hu.ne_zero

theorem pin_level [Nonempty ι] {A : Mat ι} {i : ι} (ha : A.IsHermitian)
    (hu : IsUnit (lifted A i).det) : pin A i i i = 1 := by
  obtain ⟨v,hv,he⟩ := bottom_eigen ha
  have hl : lifted A i *ᵥ v = v i • Pi.single i 1 := by
    rw [lifted, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, he, sub_self, zero_add,
      single_mulVec_eq, one_mul]
  have hr := congrArg (pin A i).mulVec hl
  change pin A i *ᵥ lifted A i *ᵥ v = pin A i *ᵥ (v i • Pi.single i 1) at hr
  rw [mulVec_mulVec, pin, nonsing_inv_mul _ hu, one_mulVec, mulVec_smul, mulVec_single_one] at hr
  have hn : v i ≠ 0 := by
    intro h
    rw [h, zero_smul] at hr
    rw [hr, star_zero, zero_dotProduct] at hv
    exact zero_ne_one hv
  apply mul_left_cancel₀ hn
  rw [mul_one]
  exact (congrFun hr i).symm

def reciprocalGap (E : ι → ℝ) (i k : ι) : ℂ :=
  if k = i then 1 else ((E k : ℂ) - E i)⁻¹

theorem pin_diagonal (E : ι → ℝ) {i : ι} (hi : ∀ k, E i ≤ E k)
    (hs : ∀ k, E k = E i → k = i) :
    let A : Mat ι := diagonal (fun k => (E k : ℂ))
    IsUnit (lifted A i).det ∧ pin A i = diagonal (reciprocalGap E i) := by
  dsimp only
  have hr : lifted (diagonal (fun k => (E k : ℂ))) i * diagonal (reciprocalGap E i) = 1 := by
    rw [lifted, bottom_diagonal _ hi]
    ext k l
    rw [mul_diagonal, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      diagonal_apply, Matrix.one_apply, Matrix.single_apply]
    by_cases hkl : k = l
    · subst l
      by_cases hk : k = i
      · subst k
        simp [reciprocalGap]
      have hn : (E k : ℂ) - E i ≠ 0 :=
        sub_ne_zero.mpr (by exact_mod_cast show E k ≠ E i from fun h => hk (hs k h))
      simp [reciprocalGap, hk, Ne.symm hk, hn]
    · have ha : ¬ (i = k ∧ i = l) := by rintro ⟨rfl,rfl⟩; exact hkl rfl
      simp [hkl,ha]
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).mp
    ⟨⟨_,_,hr,mul_eq_one_comm.mp hr⟩,rfl⟩, inv_eq_right_inv hr⟩

theorem inv_continuous_at {A : Mat ι} (hu : IsUnit A.det) :
    ContinuousAt (Inv.inv : Mat ι → Mat ι) A := by
  apply continuousAt_matrix_inv
  rw [show (Ring.inverse : ℂ → ℂ) = (·⁻¹) by funext z; exact Ring.inverse_eq_inv z]
  exact continuousAt_inv₀ hu.ne_zero

theorem det_near {A : Mat ι} (hu : IsUnit A.det) :
    ∀ᶠ B in 𝓝 A, IsUnit B.det := by
  simp only [isUnit_iff_ne_zero]
  exact continuous_id.matrix_det.continuousAt.eventually_ne hu.ne_zero

theorem inv_diff {A C : Mat ι} (ha : IsUnit A.det) (hc : IsUnit C.det) :
    A⁻¹ * (A-C) * C⁻¹ = -(A⁻¹ - C⁻¹) := by
  rw [Matrix.mul_sub, Matrix.sub_mul, nonsing_inv_mul A ha, one_mul, Matrix.mul_assoc,
    mul_nonsing_inv C hc, mul_one, neg_sub]

theorem inv_deriv {Q : ℝ → Mat ι} {P : Mat ι} {a : ℝ} (hq : HasDerivAt Q P a)
    (hu : IsUnit (Q a).det) :
    HasDerivAt (fun x => (Q x)⁻¹) (-((Q a)⁻¹ * P * (Q a)⁻¹)) a := by
  have hc := hq.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {a}ᶜ))
  have h := (((inv_continuous_at hu).tendsto.comp hc).mul
    (hasDerivAt_iff_tendsto_slope.mp hq)).mul_const (Q a)⁻¹
  refine hasDerivAt_iff_tendsto_slope.mpr (h.neg.congr' ?_)
  filter_upwards [hc.eventually (det_near hu)] with x hx
  simp only [Function.comp_apply, slope, vsub_eq_sub, Matrix.mul_smul, Matrix.smul_mul,
    inv_diff hx hu, smul_neg, neg_neg]

theorem pin_secant [Nonempty ι] {A C : Mat ι} {i : ι}
    (hA : A.IsHermitian) (hC : C.IsHermitian)
    (ha : IsUnit (lifted A i).det) (hc : IsUnit (lifted C i).det) :
    (pin A i * (A - C) * pin C i) i i =
      (bottom A - bottom C) • (pin A i * pin C i) i i := by
  have h : lifted A i - lifted C i =
      A - C - (bottom A - bottom C : ℝ) • (1 : Mat ι) := by
    simp only [lifted, sub_smul, Complex.coe_smul]
    abel
  have he := inv_diff ha hc
  rw [h, Matrix.mul_sub, Matrix.mul_smul, mul_one, Matrix.sub_mul, Matrix.smul_mul] at he
  change pin A i * (A - C) * pin C i - (bottom A - bottom C : ℝ) • (pin A i * pin C i) =
    -(pin A i - pin C i) at he
  have he' := congrArg (fun M : Mat ι => M i i) he
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
    pin_level hA ha, pin_level hC hc, sub_self, neg_zero] at he'
  exact sub_eq_zero.mp he'

omit [Fintype ι] [DecidableEq ι] in
theorem re_entry_cont (i k : ι) : Continuous (fun M : Mat ι => (M i k).re) := by
  fun_prop

theorem re_entry_deriv {Q : ℝ → Mat ι} {P : Mat ι} {a : ℝ} (h : HasDerivAt Q P a)
    (i k : ι) : HasDerivAt (fun x => (Q x i k).re) (P i k).re a :=
  real_deriv ((Matrix.entryLinearMap ℝ ℂ i k : Mat ι →ₗ[ℝ] ℂ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt a h)

theorem bottom_deriv [Nonempty ι] {Q : ℝ → Mat ι} {P : Mat ι} {a : ℝ} (hq : HasDerivAt Q P a)
    (herm : ∀ x, (Q x).IsHermitian) {i : ι} (hu : IsUnit (lifted (Q a) i).det)
    (hd : ((pin (Q a) i * pin (Q a) i) i i).re ≠ 0) :
    HasDerivAt (fun x => bottom (Q x))
      (((pin (Q a) i * P * pin (Q a) i) i i).re / ((pin (Q a) i * pin (Q a) i) i i).re) a := by
  have hc := hq.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {a}ᶜ))
  have hr := (pin_continuous hu).tendsto.comp hc
  have hf := (re_entry_cont i i).continuousAt.tendsto.comp
    ((hr.mul (hasDerivAt_iff_tendsto_slope.mp hq)).mul_const (pin (Q a) i))
  have hg := (re_entry_cont i i).continuousAt.tendsto.comp (hr.mul_const (pin (Q a) i))
  refine hasDerivAt_iff_tendsto_slope.mpr ((hf.div hg hd).congr' ?_)
  filter_upwards [((lifted_continuous i).continuousAt.tendsto.comp hc).eventually (det_near hu),
    hg.eventually (isOpen_ne.mem_nhds hd)] with x hx hn
  simp only [Pi.div_apply, Function.comp_apply, slope, vsub_eq_sub,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, pin_secant (herm x) (herm a) hx hu,
    Complex.smul_re, smul_eq_mul]
  exact (div_eq_iff hn).mpr (mul_assoc _ _ _).symm

end BH

end

/-!
## Free-energy curvature at a simple ground level
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

open NormedSpace intervalIntegral
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem bottom_second [Nonempty ι] {Q W : ℝ → Mat ι} {D : Mat ι}
    (hq : ∀ x, HasDerivAt Q (W x) x) (hw : HasDerivAt W D 0)
    (herm : ∀ x, (Q x).IsHermitian) {i : ι} (hu : IsUnit (lifted (Q 0) i).det)
    (h1 : ((pin (Q 0) i * pin (Q 0) i) i i).re = 1)
    (h0 : ((pin (Q 0) i * W 0 * pin (Q 0) i) i i).re = 0) :
    let R := pin (Q 0) i
    HasDerivAt (fun x => bottom (Q x)) 0 0 ∧
    HasDerivAt (deriv fun x => bottom (Q x))
      (((R * D * R) i i).re - 2 * ((R * W 0 * R * W 0 * R) i i).re) 0 := by
  let R := fun x => pin (Q x) i
  have hb : HasDerivAt (fun x => bottom (Q x)) 0 0 := by
    have h := bottom_deriv (hq 0) herm hu (h1.trans_ne one_ne_zero)
    rwa [h0, zero_div] at h
  refine ⟨hb,?_⟩
  have hl : HasDerivAt (fun x => lifted (Q x) i) (W 0) 0 := by
    have h := ((hq 0).fun_sub (hb.ofReal_comp.smul_const (1 : Mat ι))).add_const (Matrix.single i i 1)
    simpa only [Complex.ofReal_zero, zero_smul, sub_zero, lifted] using! h
  have hr : HasDerivAt R (-(R 0 * W 0 * R 0)) 0 := inv_deriv hl hu
  have hn := re_entry_deriv ((hr.fun_mul hw).fun_mul hr) i i
  have hd := re_entry_deriv (hr.fun_mul hr) i i
  have hz : ((R 0 * R 0) i i).re ≠ 0 := h1.trans_ne one_ne_zero
  have h := hn.div hd hz
  have he : ((-(R 0 * W 0 * R 0) * W 0 + R 0 * D) * R 0 +
      R 0 * W 0 * -(R 0 * W 0 * R 0)) =
      R 0 * D * R 0 - (R 0 * W 0 * R 0 * W 0 * R 0) - (R 0 * W 0 * R 0 * W 0 * R 0) := by
    simp only [Matrix.add_mul, neg_mul, mul_neg, Matrix.mul_assoc]
    abel
  change ((R 0 * R 0) i i).re = 1 at h1
  change ((R 0 * W 0 * R 0) i i).re = 0 at h0
  rw [h0, h1, zero_mul, sub_zero, mul_one, one_pow, div_one, he, Matrix.sub_apply,
    Matrix.sub_apply, Complex.sub_re, Complex.sub_re, sub_sub, ← two_mul] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [hl.continuousAt.tendsto.eventually (det_near hu),
    hd.continuousAt.eventually_ne hz] with x hx hN
  exact (bottom_deriv (hq x) herm hx hN).deriv

theorem unique_prob (E : ι → ℝ) {i : ι} (hi : ∀ k, E i ≤ E k)
    (hs : ∀ k, E k = E i → k = i) (j : ι) :
    prob E 0 j = if j = i then 1 else 0 := by
  have hf (k : ι) : factor E 0 k = if k = i then 1 else 0 := by
    have hm : (∀ a, E k ≤ E a) ↔ k = i :=
      ⟨fun h => hs k (le_antisymm (h i) (hi k)), fun h => h.symm ▸ hi⟩
    simp [factor,hm]
  simp [prob,hf]

theorem zero_loss (E : ι → ℝ) {i : ι} (hi : ∀ k, E i ≤ E k)
    (hs : ∀ k, E k = E i → k = i) {J : Matrix ι ι ℝ} (hj : Jᵀ = -J) :
    (∑ k, ∑ l, staticLine E 0 J k l) = 2 * ∑ k, (J i k)^2 / (E k - E i) := by
  let f := fun k => (J i k)^2 / (E k - E i)
  have he (k l : ι) : staticLine E 0 J k l =
      (if k = i then f l else 0) + (if l = i then f k else 0) := by
    have hn (a : ι) : J a i = -J i a := congrArg (fun A : Matrix ι ι ℝ => A i a) hj
    by_cases hk : k = i
    · subst k
      by_cases hl : l = i
      · subst l
        simp [staticLine, line, f]
      have hne : E i ≠ E l := fun h => hl (hs l h.symm)
      simp [staticLine, line, hl, hne, f, unique_prob E hi hs]
      ring
    by_cases hl : l = i
    · subst l
      have hne : E k ≠ E i := fun h => hk (hs k h)
      simp [staticLine, line, hk, hne, f, unique_prob E hi hs, hn]
      rw [← neg_sub (E k) (E i)]
      simp only [div_eq_mul_inv, inv_neg]
      ring
    simp [staticLine, line, hk, hl, unique_prob E hi hs]
  simp_rw [he, sum_add_distrib]
  rw [sum_comm (f := fun k l => if k = i then f l else 0)]
  simp [two_mul,f]

theorem pin_current (E : ι → ℝ) {i : ι} {J : Matrix ι ι ℝ} (hj : Jᵀ = -J) :
    let R := diagonal (reciprocalGap E i)
    let W := Complex.I • complexify J
    ((R * W * R * W * R) i i).re = ∑ k, (J i k)^2 / (E k - E i) := by
  dsimp only
  rw [mul_diagonal, show reciprocalGap E i i = 1 by simp [reciprocalGap], mul_one,
    Matrix.mul_apply, Complex.re_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_diagonal, diagonal_mul, show reciprocalGap E i i = 1 by simp [reciprocalGap],
    one_mul, mul_right_comm, current_pair hj]
  by_cases hk : k = i
  · subst k
    simp [diag_skew hj]
  rw [reciprocalGap, ite_eq_right hk, ← Complex.ofReal_sub, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, Complex.ofReal_re, div_eq_mul_inv]

theorem ground_curvature [Nonempty ι] (E : ι → ℝ) {i : ι} (hi : ∀ k, E i ≤ E k)
    (hs : ∀ k, E k = E i → k = i) {D J : Matrix ι ι ℝ}
    (hD : Dᵀ = D) (hJ : Jᵀ = -J) :
    HasDerivAt (fun x => free 0 (pert E D J x)) 0 0 ∧
    HasDerivAt (deriv fun x => free 0 (pert E D J x)) (curvature E 0 D J) 0 := by
  have hp := pin_diagonal E hi hs
  have hu : IsUnit (lifted (pert E D J 0) i).det := by rw [pert_zero]; exact hp.1
  have he : pin (pert E D J 0) i = diagonal (reciprocalGap E i) := by rw [pert_zero]; exact hp.2
  have hr : reciprocalGap E i i = 1 := by simp [reciprocalGap]
  have h1 : ((pin (pert E D J 0) i * pin (pert E D J 0) i) i i).re = 1 := by
    rw [he, mul_diagonal, diagonal_apply_eq, hr, one_mul, Complex.one_re]
  have h0 : ((pin (pert E D J 0) i * velocity D J 0 * pin (pert E D J 0) i) i i).re = 0 := by
    rw [he, mul_diagonal, diagonal_mul, hr, one_mul, mul_one, velocity_zero]
    simp [complexify,diag_skew hJ]
  have hx := bottom_second (pert_deriv E D J) (velocity_deriv D J)
    (pert_hermitian E hD hJ) hu h1 h0
  simp only [free, ite_true, curvature, unique_prob E hi hs, ite_mul, zero_mul, one_mul,
    sum_ite_eq', mem_univ, zero_loss E hi hs hJ]
  dsimp only at hx
  rw [he, mul_diagonal _ (diagonal _ * complexify D), diagonal_mul, hr, one_mul, mul_one,
    velocity_zero] at hx
  have hj := pin_current E (i := i) hJ
  dsimp only at hj
  rw [hj] at hx
  exact hx

theorem all_curvature [Nonempty ι] (E : ι → ℝ) {i : ι} (hi : ∀ k, E i ≤ E k)
    (hs : ∀ k, E k = E i → k = i) {D J : Matrix ι ι ℝ}
    (hD : Dᵀ = D) (hJ : Jᵀ = -J) {T : ℝ} (hT : 0 ≤ T) :
    HasDerivAt (fun x => free T (pert E D J x)) 0 0 ∧
    HasDerivAt (deriv fun x => free T (pert E D J x)) (curvature E T D J) 0 := by
  rcases hT.eq_or_lt with h|h
  · subst T
    exact ground_curvature E hi hs hD hJ
  · exact thermal_curvature E h D hJ

end BH

end

/-!
## Physical twist response and the Drude atom in the two-sided convention
-/

section

open Classical Matrix Finset Filter Topology
open scoped ComplexConjugate

namespace BH

variable {L N : ℕ}

def rotate (g : ℝ) (A : Op L N) : Op L N := (modes L N g)ᵀ * A * modes L N g

theorem rotate_dia (L N : ℕ) (g : ℝ) (j : Axis) :
    (rotate g (dia L N j))ᵀ = rotate g (dia L N j) := by
  simp only [rotate, dia, transpose_mul, transpose_add, transpose_transpose, add_comm,
    Matrix.mul_assoc]

theorem rotate_skew (L N : ℕ) (g : ℝ) (j : Axis) :
    (rotate g (skew L N j))ᵀ = -rotate g (skew L N j) := by
  simp only [rotate, transpose_mul, transpose_transpose, skew_transpose,
    Matrix.mul_assoc, mul_neg, neg_mul]

theorem rotated_average (g T : ℝ) (A : Op L N) :
    ∑ i, prob (energies L N g) T i * rotate g A i i = avg g T A := by
  simp only [avg_eq, rotate, sandwich_entry, mode]

theorem rotated_free (L N : ℕ) (g T : ℝ) (j : Axis) (a : ℝ) :
    free T (twisted L N g j a) =
      free T (pert (energies L N g) (rotate g (dia L N j)) (rotate g (skew L N j)) a) := by
  let U := complexify (modes L N g)
  have hl : Uᴴ * U = 1 := by
    unfold U
    rw [complexify_star, ← complexify_mul, modes_left, complexify_one]
  have hr : U * Uᴴ = 1 := mul_eq_one_comm.mp hl
  rw [← free_conj U hl hr, rotate, rotate, ← pert_expansion _ _ _ _ _ (diag_H L N g)]
  rfl

theorem twisted_hermitian (L N : ℕ) (g : ℝ) (j : Axis) (a : ℝ) :
    (twisted L N g j a).IsHermitian := by
  have hd : (dia L N j)ᵀ = dia L N j := by
    rw [dia, transpose_add, transpose_transpose, add_comm]
  change (complexify (H L N g) + ((1 - Real.cos a : ℝ) : ℂ) • complexify (dia L N j) +
    ((Real.sin a : ℂ) * Complex.I) • complexify (skew L N j)).IsHermitian
  simp only [IsHermitian, conjTranspose_add, conjTranspose_smul,
    complexify_star, H_symm, hd, skew_transpose, complexify_neg, Complex.star_def,
    Complex.conj_ofReal, map_mul, Complex.conj_I, mul_neg, neg_smul, smul_neg, neg_neg]

def stat (L N : ℕ) (g T : ℝ) (j : Axis) : ℝ :=
  curvature (energies L N g) T (rotate g (dia L N j)) (rotate g (skew L N j))

theorem free_second (L N : ℕ) (g : ℝ) {T : ℝ} (hT : 0 ≤ T) (j : Axis) :
    HasDerivAt (fun x => free T (twisted L N g j x)) 0 0 ∧
    HasDerivAt (deriv fun x => free T (twisted L N g j x)) (stat L N g T j) 0 := by
  obtain ⟨i,hi,hs⟩ := unique_ground L N g
  simp only [rotated_free]
  exact all_curvature _ hi (fun k hk => hs k (fun a => hk ▸ hi a))
    (rotate_dia L N g j) (rotate_skew L N g j) hT

theorem rescale_deriv (f : ℝ → ℝ) {b : ℝ} (hb : b ≠ 0) (x : ℝ) :
    deriv (fun y => f (y / b)) x = deriv f (x / b) / b := by
  by_cases h : DifferentiableAt ℝ f (x / b)
  · have hd := h.hasDerivAt.comp x ((hasDerivAt_id' x).div_const b)
    simpa only [Function.comp_def, div_eq_mul_inv, one_mul] using hd.deriv
  have hn : ¬ DifferentiableAt ℝ (fun y => f (y/b)) x := by
    intro hd
    have hx := hd.hasDerivAt.comp_of_eq (x/b) ((hasDerivAt_id' (x/b)).mul_const b)
      (div_mul_cancel₀ x hb).symm
    apply h
    simpa only [Function.comp_def, mul_div_cancel_right₀ _ hb] using hx.differentiableAt
  rw [deriv_zero_of_not_differentiableAt h, deriv_zero_of_not_differentiableAt hn, zero_div]

theorem physical_derivs (L N : ℕ) (t U : ℝ) {T : ℝ} (hT : 0 ≤ T) (j : Axis) :
    HasDerivAt (freePhysical L N t U T j) 0 0 ∧
    HasDerivAt (deriv (freePhysical L N t U T j))
      (t * stat L N (U / t) T j / (L + 3 : ℝ)^2) 0 := by
  let f := fun a => free T (twisted L N (U/t) j a)
  let b : ℝ := L + 3
  have hb : b ≠ 0 := by unfold b; positivity
  obtain ⟨hd,he⟩ := free_second L N (U/t) hT j
  have hx := (hasDerivAt_id' (0:ℝ)).div_const b
  constructor
  · have h := (hd.comp_of_eq 0 hx (zero_div b).symm).const_mul t
    simpa only [Function.comp_def, zero_mul, mul_zero, freePhysical,b] using! h
  · have h := ((he.comp_of_eq 0 hx (zero_div b).symm).div_const b).const_mul t
    have heq : deriv (freePhysical L N t U T j) = fun x => t * (deriv f (x/b) / b) := by
      funext x
      change deriv (fun y => t * f (y/b)) x = _
      rw [deriv_const_mul_field, rescale_deriv f hb]
    rw [heq]
    have he' : t * (stat L N (U / t) T j * (1 / b) / b) =
        t * stat L N (U / t) T j / b^2 := by field_simp
    rw [he'] at h
    exact h

theorem stiffness_eq (L N : ℕ) {t : ℝ} (ht : 0 < t) (U : ℝ) {T : ℝ} (hT : 0 ≤ T) (j : Axis) :
    stiffness L N t U T j / t = stat L N (U/t) T j / volume L := by
  rw [stiffness, (physical_derivs L N t U hT j).2.deriv]
  have hv := volume_pos L
  field_simp

def elastic (L N : ℕ) (g T : ℝ) (j : Axis) : ℝ :=
  let E := energies L N g
  let J := rotate g (skew L N j)
  (∑ i, ∑ k, if E i = E k then prob E T i / T * (J i k)^2 else 0) / volume L

theorem elastic_nonneg (L N : ℕ) (g : ℝ) {T : ℝ} (hT : 0 ≤ T) (j : Axis) :
    0 ≤ elastic L N g T j := by
  unfold elastic
  refine div_nonneg (sum_nonneg fun i _ => sum_nonneg fun k _ => ?_) (volume_pos _).le
  split
  · exact mul_nonneg (div_nonneg (prob_nonneg _ _ _) hT) (sq_nonneg _)
  · exact le_rfl

theorem elastic_zero (L N : ℕ) (g : ℝ) (j : Axis) : elastic L N g 0 j = 0 := by
  simp [elastic]

theorem optical_identity (L N : ℕ) {t : ℝ} (ht : 0 < t) (U : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (j : Axis) :
    drude L N (U/t) T j = stiffness L N t U T j / t + elastic L N (U/t) T j := by
  rw [stiffness_eq L N ht U hT j, stat, curvature, rotated_average]
  simp only [elastic, staticLine, sum_add_distrib, drude, rotate]
  ring

theorem optical_chain (L N : ℕ) {t : ℝ} (ht : 0 < t) (U : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (j : Axis) :
    stiffness L N t U T j / t ≤ drude L N (U/t) T j ∧ drude L N (U/t) T j ≤ 2 * rho L N := by
  refine ⟨?_, drude_le _ _ _ hT _⟩
  rw [optical_identity L N ht U hT]
  exact le_add_of_nonneg_right (elastic_nonneg _ _ _ hT _)

theorem ground_optical (L N : ℕ) {t : ℝ} (ht : 0 < t) (U : ℝ) (j : Axis) :
    drude L N (U/t) 0 j = stiffness L N t U 0 j / t := by
  rw [optical_identity L N ht U le_rfl, elastic_zero, add_zero]

theorem free_stiffness (L N : ℕ) {t : ℝ} (ht : 0 < t) (j : Axis) :
    stiffness L N t 0 0 j / t = 2 * rho L N := by
  rw [← ground_optical L N ht, zero_div, free_drude]

end BH

end
