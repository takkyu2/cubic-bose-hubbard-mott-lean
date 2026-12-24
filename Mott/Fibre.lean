module

public import Mott.Product

/-! Counting a distinguished particle in each orbit fixes the relative sector normalizations. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott.Rep

variable {L M n m : ℕ} {p g : ℝ}

theorem cons_pack (x : Site L) (X : Labels L n) :
    pack (Fin.cons x X) = x ::ₛ pack X := by
  apply Sym.ext
  apply Multiset.ext.mpr
  intro y
  change occ _ y = occ _ y
  rw [occ_cons_nat,occ_pack,occ_pack,card_filter,card_filter,Fin.sum_univ_succ]
  simp [add_comm,eq_comm]

theorem copies_sum (m : Fock L n) :
    copies m = ∑ X : Labels L n, if pack X = m then (1:ℝ) else 0 := by
  simp [copies,Fintype.card_subtype]

theorem marked_count (m : Fock L n) (x : Site L) (i : Fin (n+1)) :
    (∑ X : Labels L (n+1), if pack X = x ::ₛ m then
      (if X i = x then (1:ℝ) else 0) else 0) = copies m := by
  let σ := Equiv.swap (0 : Fin (n+1)) i
  let e : Equiv.Perm (Labels L (n+1)) := σ.arrowCongr (Equiv.refl _)
  have he (X : Labels L (n+1)) : e X = X ∘ σ.symm := rfl
  rw [← Equiv.sum_comp e]
  have hi : σ.symm i = 0 := by simp [σ]
  simp only [he,pack_perm,Function.comp_apply,hi]
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Site L)),Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single x]
  · rw [copies_sum]
    refine sum_congr rfl fun X _ => ?_
    change (if pack (Fin.cons x X) = x ::ₛ m then
      (if (Fin.cons x X : Labels L (n+1)) 0 = x then (1:ℝ) else 0) else 0) = _
    have hiff : x ::ₛ pack X = x ::ₛ m ↔ pack X = m :=
      cons_cancel _ _ _
    simp [cons_pack,hiff]
  intro y hy
  refine sum_eq_zero fun X _ => ?_
  change (if pack (Fin.cons y X) = x ::ₛ m then
    (if (Fin.cons y X : Labels L (n+1)) 0 = x then (1:ℝ) else 0) else 0) = _
  simp [hy]

theorem copies_cons (m : Fock L n) (x : Site L) :
    copies (x ::ₛ m) * (occ m x + (1:ℝ)) = (n+1:ℝ) * copies m := by
  have h := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun i _ => marked_count m x i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,sum_comm] at h
  rw [← h,copies_sum,sum_mul]
  refine sum_congr rfl fun X _ => ?_
  by_cases hX : pack X = x ::ₛ m
  · have hc := occ_pack X x
    rw [hX,occ_cons_nat,ite_eq_left rfl] at hc
    simp [hX,← hc]
  simp [hX]

def value (v : Fock L n → ℝ) (m : Fock L n) := v m / Real.sqrt (copies m)

theorem ann_value (x : Site L) (v : Fock L (n+1) → ℝ) (m : Fock L n) :
    value (ann n x *ᵥ v) m = Real.sqrt (n+1:ℝ) * value v (x ::ₛ m) := by
  have h1 := Real.sqrt_pos.mpr (copies_pos m)
  have h2 := Real.sqrt_pos.mpr (copies_pos (x ::ₛ m))
  have he := congrArg Real.sqrt (copies_cons m x)
  rw [Real.sqrt_mul (copies_pos _).le,Real.sqrt_mul (by positivity)] at he
  rw [value,value,mulVec,dotProduct,Fintype.sum_eq_single (x ::ₛ m)]
  · simp only [ann,of_apply,ite_true]
    field_simp
    linear_combination v (x ::ₛ m) * he
  intro k hk
  simp [ann,hk.symm]

theorem cre_value (x : Site L) (v : Fock L n → ℝ) (m : Fock L n) :
    Real.sqrt (n+1:ℝ) * value ((ann n x)ᵀ *ᵥ v) (x ::ₛ m) =
    (occ m x+1:ℝ) * value v m := by
  have h1 := Real.sqrt_pos.mpr (copies_pos m)
  have h2 := Real.sqrt_pos.mpr (copies_pos (x ::ₛ m))
  have he := congrArg Real.sqrt (copies_cons m x)
  rw [Real.sqrt_mul (copies_pos _).le,Real.sqrt_mul (by positivity)] at he
  rw [value,value,mulVec,dotProduct,Fintype.sum_eq_single m]
  · simp only [ann,of_apply,transpose_apply,ite_true]
    field_simp
    have hq := Real.sq_sqrt (show 0 ≤ (occ m x+1:ℝ) by positivity)
    linear_combination -Real.sqrt (occ m x + (1:ℝ))*v m * he +
      Real.sqrt (copies (x ::ₛ m))*v m*hq
  intro k hk
  simp [ann,hk]

variable {t : Mask M} {i : Fin M}

theorem sub_update_out (h : t.card = n) (hi : i ∉ t) (X : Labels L M) (y : Site L) :
    sub h (Function.update X i y) = sub h X := by
  funext k
  have hh : idx h k ≠ i := fun he => hi (he ▸ idx_mem h k)
  simp [sub,hh]

theorem sub_cons (h : t.card = n+1) (hi : i ∈ t) (k : (t.erase i).card = n)
    (X : Labels L M) :
    pack (sub h X) = X i ::ₛ pack (sub k X) := by
  apply Sym.ext
  apply Multiset.ext.mpr
  intro y
  suffices (occ (pack (sub h X)) y : ℝ) = occ (X i ::ₛ pack (sub k X)) y by exact_mod_cast this
  rw [occ_cons,sub_occ,sub_occ,← sum_erase_add _ _ hi]
  simp [sameSite,eq_comm]

theorem sub_change (h : t.card = n+1) (hi : i ∈ t) (k : (t.erase i).card = n)
    (X : Labels L M) (y : Site L) :
    pack (sub h (Function.update X i y)) = y ::ₛ pack (sub k X) := by
  rw [sub_cons h hi k,Function.update_self,sub_update_out k (notMem_erase _ _)]

theorem piece_cre (x : Site L) (u : Fock L n → ℝ) (X : Labels L M) (t : Mask M) :
    (∑ i ∈ t, if X i = x then piece u X (t.erase i) else 0) =
      Real.sqrt (n+1:ℝ) * piece ((ann n x)ᵀ *ᵥ u) X t := by
  by_cases ht : t.card = n+1
  · conv_rhs => rw [piece,dite_eq_left ht,B_mulVec]
    by_cases h : occ (pack (sub ht X)) x = 0
    · have hi : ∀ i ∈ t, X i ≠ x := by
        intro i hi hh
        rw [sub_cons ht hi (by rw [card_erase_of_mem hi,ht]; omega),hh] at h
        simp [occ] at h
      have hz : ((ann n x)ᵀ *ᵥ u) (pack (sub ht X)) = 0 := by
        rw [mulVec,dotProduct]
        exact sum_eq_zero fun k _ => by simp [ann,no_cons x h k]
      rw [hz,zero_div,mul_zero]
      exact sum_eq_zero fun i hi' => by rw [ite_eq_right (hi i hi')]
    obtain ⟨a,ha⟩ := occ_extract x h
    rw [ha]
    change _ = Real.sqrt _ * value _ _
    rw [cre_value,show (occ a x : ℝ) + 1 = occ (pack (sub ht X)) x by
      rw [ha,occ_cons]; simp [sameSite],sub_occ,sum_mul]
    refine sum_congr rfl fun i hi => ?_
    by_cases hx : X i = x
    · have k : (t.erase i).card = n := by rw [card_erase_of_mem hi,ht]; omega
      rw [ite_eq_left hx,ite_eq_left hx,one_mul,piece,dite_eq_left k,B_mulVec]
      rw [sub_cons ht hi k,hx] at ha
      rw [(cons_cancel _ _ _).mp ha]; rfl
    simp [hx]
  conv_rhs => rw [piece,dite_eq_right ht,mul_zero]
  refine sum_eq_zero fun i hi => ?_
  have he : (t.erase i).card ≠ n := by
    have := card_pos.mpr ⟨i,hi⟩
    rw [card_erase_of_mem hi]; omega
  simp [piece,he]

theorem piece_ann (hi : i ∉ t) (y : Site L) (v : Fock L (m+1) → ℝ) (X : Labels L M) :
    Real.sqrt (m+1:ℝ) * piece v (Function.update X i y) (insert i t) =
      piece (ann m y *ᵥ v) X t := by
  by_cases ht : t.card = m
  · have k : (insert i t).card = m+1 := by rw [card_insert_of_notMem hi,ht]
    have e : ((insert i t).erase i).card = m := by rw [erase_insert hi,ht]
    rw [piece,piece,dite_eq_left k,dite_eq_left ht,B_mulVec,B_mulVec,
      sub_change k (mem_insert_self _ _) e]
    change _ = value _ _
    rw [ann_value]
    have hsub (s : Mask M) (hs : s = t) (he : s.card = m) : sub he X = sub ht X := by
      subst s; rfl
    rw [hsub _ (erase_insert hi) e]; rfl
  have k : (insert i t).card ≠ m+1 := by rw [card_insert_of_notMem hi]; omega
  simp [piece,k,ht]

end Mott.Rep
