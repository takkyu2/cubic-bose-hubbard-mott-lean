module

public import Mott.Twin

/-! Split a labeled wave into its two colors, count pairs and exchange colliding labels. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott.Rep

variable {L M n m : ℕ} {p g : ℝ}

def order {t : Mask M} (h : t.card = n) : Fin n ≃ ↥t :=
  Fintype.equivOfCardEq (by simp [h])

def idx {t : Mask M} (h : t.card = n) (i : Fin n) : Fin M := (order h i).val
def sub {t : Mask M} (h : t.card = n) (X : Labels L M) : Labels L n := X ∘ idx h

variable {t : Mask M}

theorem idx_mem (h : t.card = n) (i : Fin n) : idx h i ∈ t := (order h i).property

theorem idx_inj (h : t.card = n) : Function.Injective (idx h) :=
  Subtype.val_injective.comp (order h).injective

theorem sub_sum (h : t.card = n) (f : Fin M → ℝ) :
    ∑ i, f (idx h i) = ∑ i ∈ t, f i := by
  conv_rhs => rw [← sum_attach]
  exact Equiv.sum_comp (order h) (fun i : ↥t => f i)

theorem sub_occ (h : t.card = n) (X : Labels L M) (x : Site L) :
    (occ (pack (sub h X)) x : ℝ) = ∑ i ∈ t, if X i = x then (1:ℝ) else 0 := by
  rw [← sub_sum h,occ_pack]
  simp [sub]
  rfl

theorem pack_ext {X Y : Labels L M}
    (he : ∀ x, (occ (pack X) x : ℝ) = occ (pack Y) x) : pack X = pack Y := by
  apply Sym.ext
  apply Multiset.ext.mpr
  intro x
  exact_mod_cast he x

def combine (h : t.card = n) (k : tᶜ.card = m) (A : Labels L n) (B : Labels L m) :
    Labels L M := fun i =>
  if hi : i ∈ t then A ((order h).symm ⟨i,hi⟩) else B ((order k).symm ⟨i,mem_compl.mpr hi⟩)

@[simp] theorem sub_combine_left (h : t.card = n) (k : tᶜ.card = m)
    (A : Labels L n) (B : Labels L m) : sub h (combine h k A B) = A := by
  funext i
  simp only [sub,Function.comp_apply,combine,dite_eq_left (idx_mem h i)]
  exact congrArg A ((order h).symm_apply_apply i)

@[simp] theorem sub_combine_right (h : t.card = n) (k : tᶜ.card = m)
    (A : Labels L n) (B : Labels L m) : sub k (combine h k A B) = B := by
  funext i
  simp only [sub,Function.comp_apply,combine,dite_eq_right (mem_compl.mp (idx_mem k i))]
  exact congrArg B ((order k).symm_apply_apply i)

@[simp] theorem combine_sub (h : t.card = n) (k : tᶜ.card = m) (X : Labels L M) :
    combine h k (sub h X) (sub k X) = X := by
  funext i
  unfold combine
  split <;> simp [sub,idx]

def splitEquiv (h : t.card = n) (k : tᶜ.card = m) :
    Labels L M ≃ Labels L n × Labels L m where
  toFun X := (sub h X,sub k X)
  invFun Y := combine h k Y.1 Y.2
  left_inv := combine_sub h k
  right_inv := fun _ => by simp

theorem coll_sum (h : t.card = n) (X : Labels L M) :
    ∑ i ∈ t, ∑ j ∈ t, collision X i j = 2 * pairs (pack (sub h X)) := by
  have hrow (i : Fin M) (hi : i ∈ t) :
      ∑ j ∈ t, collision X i j = (occ (pack (sub h X)) (X i) : ℝ) - 1 := by
    rw [sub_occ,eq_sub_iff_add_eq]
    suffices ∑ j ∈ t, (collision X i j + if i = j then (1:ℝ) else 0) =
        ∑ j ∈ t, if X j = X i then (1:ℝ) else 0 by
      simpa only [sum_add_distrib,sum_ite_eq,ite_eq_left hi] using this
    refine sum_congr rfl fun j _ => ?_
    by_cases he : i = j
    · subst i; simp [collision]
    simp [collision,he,eq_comm]
  rw [sum_congr rfl hrow,pairs,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have he (x : Site L) :
      (occ (pack (sub h X)) x : ℝ) * (occ (pack (sub h X)) x - 1 : ℝ) =
        ∑ i ∈ t, if X i = x then (occ (pack (sub h X)) x - 1 : ℝ) else 0 := by
    conv_lhs => lhs; rw [sub_occ]
    simp only [sum_mul,ite_mul,one_mul,zero_mul]
  simp_rw [he]
  rw [sum_comm]
  simp

theorem both_sum {i j : Fin M} (hij : z t i ≠ z t j) (f : Fin M → ℝ)
    (hf : f i = f j) : ∑ k ∈ both i j t, f k = ∑ k ∈ t, f k := by
  have hne : j ≠ i := by rintro rfl; exact hij rfl
  rcases (z_ne_iff _ _ _).mp hij with ⟨hi,hj⟩ | ⟨hi,hj⟩
  · have he : j ∉ t.erase i := fun h => hj (mem_erase.mp h).2
    rw [both,flip,flip,ite_eq_left hi,ite_eq_right he,sum_insert he,← hf,add_sum_erase _ _ hi]
  · have he : j ∈ insert i t := mem_insert_of_mem hj
    rw [both,flip,flip,ite_eq_right hi,ite_eq_left he]
    apply add_left_cancel (a := f j)
    rw [add_sum_erase _ _ he,sum_insert hi,hf]

theorem sub_swap {i j : Fin M} (h : t.card = n) (hij : z t i ≠ z t j)
    (h' : (both i j t).card = n) {X : Labels L M} (he : X i = X j) :
    pack (sub h' X) = pack (sub h X) := by
  apply pack_ext
  intro x
  rw [sub_occ,sub_occ]
  exact both_sum hij _ (by simp [he])

theorem flip_compl (i : Fin M) (s : Mask M) : (flip i s)ᶜ = flip i sᶜ := by
  ext k
  by_cases h : k = i <;> simp [h]

theorem both_compl (i j : Fin M) (s : Mask M) : (both i j s)ᶜ = both i j sᶜ := by
  simp only [both,flip_compl]

theorem z_compl (t : Mask M) (i : Fin M) : z tᶜ i = -z t i := by
  by_cases h : i ∈ t <;> simp [z,h]

end Mott.Rep
