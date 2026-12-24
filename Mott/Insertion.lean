module

public import Mott.Fibre
public import Mott.Positive

/-! Insert a directed hop either in one color or across the two colors. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott.Rep

variable {L M n m : ℕ} {p g : ℝ}

def maskMove (b : Bool) (i : Fin M) (t : Mask M) := if b then flip i t else t

def half (x y : Site L) (b : Bool) (v : Wave L M) : Wave L M := fun X t =>
  ∑ i ∈ t, if X i = x then v (Function.update X i y) (maskMove b i t) else 0

def mark (x y : Site L) (b : Bool) (v : Wave L M) : Wave L M := fun X t =>
  ∑ i, if X i = x then z t i * v (Function.update X i y) (maskMove b i t) else 0

theorem mark_halves (x y : Site L) (b : Bool) (u : Fock L n → ℝ)
    (X : Labels L M) (t : Mask M) :
    mark x y b (tensor u u) X t =
      half x y b (tensor u u) X tᶜ - half x y b (tensor u u) X t := by
  rw [mark,← sum_add_sum_compl t,half,half,sub_eq_neg_add,← sum_neg_distrib]
  congr 1
  · exact sum_congr rfl fun i hi => by by_cases he : X i = x <;> simp [z,hi,he]
  refine sum_congr rfl fun i hi => ?_
  have hh : maskMove b i tᶜ = (maskMove b i t)ᶜ := by cases b <;> simp [maskMove,flip_compl]
  simp [z,mem_compl.mp hi,hh,tensor_compl]

theorem half_cross (x y : Site L) (u : Fock L n → ℝ) (v : Fock L (m+1) → ℝ)
    (X : Labels L M) (t : Mask M) :
    Real.sqrt (m+1:ℝ) * half x y true (tensor u v) X t =
      Real.sqrt (n+1:ℝ) * tensor ((ann n x)ᵀ *ᵥ u) (ann m y *ᵥ v) X t := by
  conv_rhs => rw [tensor,← mul_assoc,← piece_cre,sum_mul]
  rw [half,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  by_cases hx : X i = x
  · have h : i ∉ tᶜ := by simpa using hi
    rw [ite_eq_left hx,ite_eq_left hx,tensor,maskMove,ite_eq_left rfl,flip_compl,
      flip,ite_eq_left hi,flip,ite_eq_right h,← piece_ann h y v X]
    have he : piece u (Function.update X i y) (t.erase i) = piece u X (t.erase i) := by
      simp only [piece]
      split <;> simp [sub_update_out _ (notMem_erase _ _)]
    rw [he,mul_left_comm]
  simp [hx]

theorem half_same (x y : Site L) (u : Fock L n → ℝ) (v : Fock L m → ℝ)
    (X : Labels L M) (t : Mask M) :
    half x y false (tensor u v) X t = tensor (hop n x y *ᵥ u) v X t := by
  rw [half]
  by_cases h : t.card = n
  · conv_rhs => rw [tensor,piece,dite_eq_left h,B_hop,rawHop_mulVec,sum_mul]
    rw [← sub_sum h]
    refine sum_congr rfl fun i _ => ?_
    have hi := idx_mem h i
    have ho : idx h i ∉ tᶜ := by simpa using hi
    have hv : piece v (Function.update X (idx h i) y) tᶜ = piece v X tᶜ := by
      simp only [piece]
      split <;> simp [sub_update_out _ ho]
    have hu : sub h (Function.update X (idx h i) y) = Function.update (sub h X) i y := by
      funext j
      by_cases hj : j = i
      · subst j; simp [sub]
      simp [sub,hj,(idx_inj h).ne hj]
    simp only [maskMove,Bool.false_eq_true,ite_false]
    rw [tensor,hv,piece,dite_eq_left h,hu]
    by_cases hxx : X (idx h i) = x <;> simp [sub,hxx]
  simp [maskMove,tensor,piece,h]

def alt (u : Fock L n → ℝ) (v : Fock L m → ℝ) : Wave L M := tensor u v - tensor v u

theorem mark_same (x y : Site L) (u : Fock L n → ℝ) :
    mark x y false (tensor u u : Wave L M) = -alt (hop n x y *ᵥ u) u := by
  funext X t
  simp only [mark_halves,half_same,tensor_compl,alt,Pi.neg_apply,Pi.sub_apply,neg_sub]

theorem mark_cross (x y : Site L) (u : Fock L (n+1) → ℝ) :
    Real.sqrt (n+1:ℝ) • mark x y true (tensor u u : Wave L M) =
      -Real.sqrt (((n+1:ℕ):ℝ)+1) • alt ((ann (n+1) x)ᵀ *ᵥ u) (ann n y *ᵥ u) := by
  funext X t
  simp only [Pi.smul_apply,smul_eq_mul,mark_halves,mul_sub,half_cross,tensor_compl,
    alt,Pi.sub_apply]
  ring

theorem rotated_mark_bound (x y : Site L) (w : Wave L M)
    (hw : ∀ X s, 0 ≤ rot w X s) (X : Labels L M) (s : Mask M) (hs : parity s = -1) :
    |rot (mark x y false w) X s| ≤ rot (mark x y true w) X s := by
  simp only [rot,turn,mark,mul_sum]
  rw [sum_comm,sum_comm (s := (univ : Finset (Mask M))) (t := (univ : Finset (Fin M)))]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  by_cases hx : X i = x
  · let Y := Function.update X i y
    simp only [ite_eq_left hx,maskMove,ite_true,Bool.false_eq_true,ite_false]
    change |∑ t, U s t * (z t i * w Y t)| ≤ turn (tilt i (w Y)) s
    rw [turn_tilt,hs,neg_neg,one_mul]
    have hz : z s i * z s i = 1 := by by_cases h : i ∈ s <;> simp [z,h]
    have he : (∑ t, U s t * (z t i * w Y t)) = -z s i * turn (w Y) (flip i s) := by
      rw [turn,mul_sum]
      refine sum_congr rfl fun t _ => ?_
      rw [U_left,hs]
      linear_combination -U s t * z t i * w Y t * hz
    rw [he,abs_mul,abs_neg,abs_of_nonneg (show 0 ≤ turn (w Y) (flip i s) from hw Y _)]
    by_cases h : i ∈ s <;> simp [z,h]
  simp [hx]

def lift (M : ℕ) (u : Fock L n → ℝ) (v : Fock L m → ℝ) :=
  cut (-1) (rot (alt u v : Wave L M))

theorem lift_bound (x y : Site L) (hg : 0 < g) (hM : M = 2*(n+1)) (a : Part L M (-1)) :
    let u := ψ L (n+1) g
    Real.sqrt (n+1:ℝ) * |lift M (hop (n+1) x y *ᵥ u) u a| ≤
      -Real.sqrt (((n+1:ℕ):ℝ)+1) * lift M ((ann (n+1) x)ᵀ *ᵥ u) (ann n y *ᵥ u) a := by
  let u := ψ L (n+1) g
  have h := rotated_mark_bound x y (tensor u u) (base_nn _ _ _ hg hM) a.1 _ a.2.property
  have hn (w : Wave L M) : rot (-w) = -rot w := by
    simpa only [neg_one_smul] using rot_smul (-1) w
  rw [mark_same,hn,Pi.neg_apply,Pi.neg_apply,abs_neg] at h
  have hc := congrArg rot (mark_cross (M := M) x y u)
  rw [rot_smul,rot_smul] at hc
  have ha := congrFun (congrFun hc a.1) a.2.val
  simp only [Pi.smul_apply,smul_eq_mul] at ha
  exact (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans_eq ha

end Mott.Rep
