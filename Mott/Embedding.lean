module

public import Mott.Local

/-! The exact relation between the full occupation space and each symmetric particle sector. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

def put : (Fock L N → ℝ) →ₗ[ℝ] Vec L where
  toFun u := ∑ m, u m • ket (occ m)
  map_add' := by intro u v; simp [add_smul,sum_add_distrib]
  map_smul' := by intro r u; simp [smul_sum,smul_smul]

def get (N : ℕ) : Vec L →ₗ[ℝ] (Fock L N → ℝ) where
  toFun u m := u (occ m)
  map_add' := by intro u v; rfl
  map_smul' := by intro r u; rfl

theorem put_get (u : Fock L N → ℝ) (v : Vec L) : ip (put u) v = u ⬝ᵥ get N v := by
  simp only [put,LinearMap.coe_mk,AddHom.coe_mk,map_sum,LinearMap.sum_apply,map_smul,
    LinearMap.smul_apply,smul_eq_mul,ip_ket]
  rfl

theorem put_eq (u : Fock L N → ℝ) (s : Config L) :
    put u s = ∑ m, if occ m = s then u m else 0 := by
  simp [put,Finsupp.finsetSum_apply,Finsupp.smul_apply,mul_ite]

theorem occ_inj : Function.Injective (occ (L := L) (N := N)) := by
  intro m n h; exact Sym.ext (Multiset.ext.mpr fun x => congrFun h x)

@[simp] theorem put_occ (u : Fock L N → ℝ) (m : Fock L N) : put u (occ m) = u m := by
  simp only [put_eq,occ_inj.eq_iff,sum_ite_eq',mem_univ,ite_true]

theorem put_diff (u : Fock L N → ℝ) (s : Config L) (h : (∑ x, s x) ≠ N) :
    put u s = 0 := by
  rw [put_eq]
  exact sum_eq_zero fun m _ => ite_eq_right (show occ m ≠ s from fun hh => h (hh ▸ occupation_sum m))

theorem put_nn {u : Fock L N → ℝ} (h : 0 ≤ u) : 0 ≤ put u := by
  intro s; rw [put_eq]
  exact sum_nonneg fun m _ => by split; exact h _; exact le_rfl

@[simp] theorem get_put (u : Fock L N → ℝ) : get N (put u) = u := funext (put_occ u)
@[simp] theorem put_ip (u v : Fock L N → ℝ) : ip (put u) (put v) = u ⬝ᵥ v := by
  rw [put_get,get_put]

theorem split_vec (u : Vec L) :
    u = ∑ N ∈ u.support.image (fun s => ∑ x, s x), put (get N u) := by
  ext s
  rw [Finsupp.finsetSum_apply]
  let k := ∑ x, s x
  rw [sum_eq_single k]
  · obtain ⟨m,hm⟩ := (exact_sector s k).mpr rfl
    rw [← hm,put_occ]; rfl
  · exact fun i _ hi => put_diff _ _ (Ne.symm hi)
  intro hk
  obtain ⟨m,hm⟩ := (exact_sector s k).mpr rfl
  rw [← hm,put_occ]
  change u (occ m) = 0
  rw [hm]
  exact not_ne_iff.mp fun h => hk (mem_image.mpr ⟨s,Finsupp.mem_support_iff.mpr h,rfl⟩)

theorem c_occ (x : Site L) (m : Fock L N) :
    c x (ket (occ m)) = Real.sqrt ((occ m x : ℝ)+1) • ket (occ (x ::ₛ m)) := by
  have he : Function.update (occ m) x (occ m x + 1) = occ (x ::ₛ m) := by
    funext z; by_cases hz : z = x <;> simp [occ_cons_nat,hz]
  simp [c,raise,amp,he]

theorem b_occ (x : Site L) (m : Fock L N) :
    b x (ket (occ (x ::ₛ m))) = Real.sqrt ((occ m x : ℝ)+1) • ket (occ m) := by
  have he : Function.update (occ (x ::ₛ m)) x (occ m x) = occ m := by
    funext z; by_cases hz : z = x <;> simp [occ_cons_nat,hz]
  simp [b,lower,occ_cons_nat,amp,he]

theorem b_empty (x : Site L) (s : Config L) (h : s x = 0) : b x (ket s) = 0 := by
  simp [b,lower,h]

theorem get_b (x : Site L) (N : ℕ) (u : Vec L) :
    get N (b x u) = ann N x *ᵥ get (N+1) u := by
  funext m
  change b x u (occ m) = _
  rw [← ip_ket,← (bc x).flip,c_occ,map_smul,LinearMap.smul_apply,smul_eq_mul,ip_ket,
    mulVec,dotProduct,Fintype.sum_eq_single (x ::ₛ m)]
  · simp only [ann,of_apply,ite_true]; rfl
  intro n hn; simp [ann,Ne.symm hn]

theorem get_c (x : Site L) (N : ℕ) (u : Vec L) :
    get (N+1) (c x u) = (ann N x)ᵀ *ᵥ get N u := by
  funext m
  change c x u (occ m) = _
  rw [← ip_ket,← bc,mulVec,dotProduct]
  by_cases h : occ m x = 0
  · rw [b_empty _ _ h,map_zero,LinearMap.zero_apply]
    exact (sum_eq_zero fun n _ => by simp [ann,no_cons x h n]).symm
  obtain ⟨p,rfl⟩ := occ_extract _ h
  rw [b_occ,map_smul,LinearMap.smul_apply,smul_eq_mul,ip_ket,Fintype.sum_eq_single p]
  · simp only [ann,transpose_apply,of_apply,ite_true]; rfl
  intro n hn
  simp [ann,hn]

theorem put_b (x : Site L) (u : Fock L (N+1) → ℝ) :
    b x (put u) = put (ann N x *ᵥ u) := by
  apply ip_ext
  intro v
  rw [ip_comm,bc,put_get,get_c,dotProduct_mulVec,← mulVec_transpose,transpose_transpose,ip_comm,put_get]

theorem put_c (x : Site L) (u : Fock L N → ℝ) :
    c x (put u) = put ((ann N x)ᵀ *ᵥ u) := by
  apply ip_ext
  intro v
  rw [ip_comm,(bc x).flip,put_get,get_b,dotProduct_mulVec,← mulVec_transpose,ip_comm,put_get]

theorem put_hop (x y : Site L) (u : Fock L N → ℝ) :
    c x (b y (put u)) = put (hop N x y *ᵥ u) := by
  cases N with
  | zero =>
    have hv : b y (put u) = 0 := by
      simp only [put,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul]
      exact sum_eq_zero fun m _ => by
        rw [b_empty _ _ (Nat.eq_zero_of_le_zero (occ_bound m y)),smul_zero]
    rw [hv,map_zero,hop_zero,zero_mulVec,map_zero]
  | succ n => rw [put_b,put_c,mulVec_mulVec,cre_ann]

end Mott.Gas
