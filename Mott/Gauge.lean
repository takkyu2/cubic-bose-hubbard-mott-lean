module

public import Mott.Static

/-! Bond-resolved commutators for real gauge potentials. Parallel edges retain separate labels. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott.Response

variable {L N : ℕ}

def bond (N : ℕ) (j : Axis) (x : Site L) := hop N x (x+step L j)
def symmetricBond (N : ℕ) (j : Axis) (x : Site L) := bond N j x + (bond N j x)ᵀ
def flux (N : ℕ) (j : Axis) (x : Site L) := (bond N j x)ᵀ - bond N j x
def current (N : ℕ) (j : Axis) (w : Site L → ℝ) : Op L N := ∑ x, w x • flux N j x
def diamag (N : ℕ) (j : Axis) (w u : Site L → ℝ) : Op L N :=
  ∑ x, (w x * u x) • symmetricBond N j x

theorem full_dia (L N : ℕ) (j : Axis) : dia L N j = ∑ x : Site L, symmetricBond N j x := by
  simp [dia,forward,symmetricBond,bond,sum_add_distrib,Matrix.transpose_sum]

theorem full_skew (L N : ℕ) (j : Axis) : skew L N j = current N j (1 : Site L → ℝ) := by
  simp [skew,forward,current,flux,bond,sum_sub_distrib,Matrix.transpose_sum]

theorem current_skew (N : ℕ) (j : Axis) (w : Site L → ℝ) :
    (current N j w)ᵀ = -current N j w := by
  simp only [current,flux,Matrix.transpose_sum,transpose_smul,transpose_sub,transpose_transpose,
    ← sum_neg_distrib,← smul_neg,neg_sub]

theorem perp (g : ℝ) (j : Axis) (w : Site L → ℝ) :
    ψ L N g ⬝ᵥ current N j w *ᵥ ψ L N g = 0 := by
  have he := avg_transpose g 0 (current N j w)
  rw [avg_ψ,avg_ψ,current_skew,neg_mulVec,dotProduct_neg] at he
  linarith

def phaseValue (f : Site L → ℝ) (m : Fock L N) := ∑ x, (occ m x : ℝ) * f x
def phase (N : ℕ) (f : Site L → ℝ) : Op L N := diagonal (phaseValue f)
def diff (f : Site L → ℝ) (j : Axis) (x : Site L) := f (x+step L j) - f x

def comm (N : ℕ) (f : Site L → ℝ) : Op L N →ₗ[ℝ] Op L N where
  toFun A := phase N f * A - A * phase N f
  map_add' A B := by rw [Matrix.mul_add,Matrix.add_mul]; abel
  map_smul' c A := by rw [Matrix.mul_smul,Matrix.smul_mul,smul_sub]; rfl

theorem phase_delta {x y : Site L} {m n : Fock L N} (h : hop N x y m n ≠ 0)
    (f : Site L → ℝ) : phaseValue f m - phaseValue f n = f x - f y := by
  have he (a : Site L) :
      (occ m a : ℝ) + (if a = y then (1:ℝ) else 0) =
        occ n a + (if a = x then (1:ℝ) else 0) := by
    exact_mod_cast hop_occ (x := a) h
  have ht := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun a _ => congrArg (· * f a) (he a))
  simp only [add_mul,sum_add_distrib,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true] at ht
  unfold phaseValue
  linarith

theorem comm_hop (N : ℕ) (x y : Site L) (f : Site L → ℝ) :
    comm N f (hop N x y) = (f x - f y) • hop N x y := by
  ext m n
  change (phase N f * hop N x y - hop N x y * phase N f) m n = _
  rw [phase,Matrix.sub_apply,diagonal_mul,mul_diagonal,Matrix.smul_apply,smul_eq_mul]
  by_cases h : hop N x y m n = 0
  · simp [h]
  rw [← phase_delta h f]; ring

theorem comm_flux (N : ℕ) (j : Axis) (x : Site L) (f : Site L → ℝ) :
    comm N f (flux N j x) = diff f j x • symmetricBond N j x := by
  rw [flux,symmetricBond,bond,hop_transpose,map_sub,comm_hop,comm_hop,diff,
    ← neg_sub (f (x+step L j)) (f x),neg_smul,sub_neg_eq_add,smul_add,add_comm]

theorem comm_sym (N : ℕ) (j : Axis) (x : Site L) (f : Site L → ℝ) :
    comm N f (symmetricBond N j x) = diff f j x • flux N j x := by
  rw [flux,symmetricBond,bond,hop_transpose,map_add,comm_hop,comm_hop,diff,
    ← neg_sub (f (x+step L j)) (f x),neg_smul,smul_sub,add_comm,← sub_eq_add_neg]

theorem comm_current (N : ℕ) (j : Axis) (u f : Site L → ℝ) :
    comm N f (current N j u) = diamag N j (diff f j) u := by
  rw [current,map_sum,diamag]
  refine sum_congr rfl fun x _ => ?_
  rw [map_smul,comm_flux,smul_smul,mul_comm]

theorem comm_H (N : ℕ) (g : ℝ) (j : Axis) (f : Site L → ℝ)
    (h : ∀ k, k ≠ j → diff f k = 0) : comm N f (H L N g) = -current N j (diff f j) := by
  have hd (d : Fock L N → ℝ) : comm N f (diagonal d) = 0 := by
    change phase N f * diagonal d - diagonal d * phase N f = 0
    rw [phase,diagonal_mul_diagonal,diagonal_mul_diagonal,sub_eq_zero]
    congr 1; funext i; ring
  have hc (k : Axis) : comm N f (dia L N k) = current N k (diff f k) := by
    rw [full_dia,map_sum,current]
    exact sum_congr rfl fun x _ => comm_sym _ _ _ _
  rw [H,map_sub,hd,zero_sub,map_sum,Fintype.sum_eq_single j,hc]
  intro k hk
  rw [hc,h k hk]
  simp [current]

theorem gauge_ψ (N : ℕ) (g : ℝ) (j : Axis) (f : Site L → ℝ)
    (h : ∀ k, k ≠ j → diff f k = 0) :
    current N j (diff f j) *ᵥ ψ L N g =
      H L N g *ᵥ phase N f *ᵥ ψ L N g - E L N g • (phase N f *ᵥ ψ L N g) := by
  have he := comm_H N g j f h
  change phase N f * H L N g - H L N g * phase N f = _ at he
  rw [← neg_inj,← neg_mulVec,← he,sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,ψ_eig,
    mulVec_smul,neg_sub]

theorem ward (N : ℕ) (g : ℝ) (j : Axis) (f u : Site L → ℝ)
    (h : ∀ k, k ≠ j → diff f k = 0) :
    avg g 0 (diamag N j (diff f j) u) =
      2 * ((current N j (diff f j) *ᵥ ψ L N g) ⬝ᵥ red L N g *ᵥ current N j u *ᵥ ψ L N g) := by
  rw [gauge_ψ N g j f h,red_relief g _ _ (perp g j u),← comm_current,avg_ψ]
  let D := phase N f
  let J := current N j u
  let v := ψ L N g
  change v ⬝ᵥ (D * J - J * D) *ᵥ v = 2 * ((D *ᵥ v) ⬝ᵥ J *ᵥ v)
  have hd : Dᵀ = D := diagonal_transpose _
  have hj : Jᵀ = -J := current_skew _ _ _
  have h1 : v ⬝ᵥ D *ᵥ J *ᵥ v = (D *ᵥ v) ⬝ᵥ J *ᵥ v := by
    rw [dotProduct_mulVec,← mulVec_transpose,hd]
  have h2 : v ⬝ᵥ J *ᵥ D *ᵥ v = -((D *ᵥ v) ⬝ᵥ J *ᵥ v) := by
    rw [dotProduct_mulVec,← mulVec_transpose,hj,neg_mulVec,neg_dotProduct,dotProduct_comm]
  rw [sub_mulVec,dotProduct_sub,← mulVec_mulVec,← mulVec_mulVec,h1,h2]; ring

end Mott.Response
