module

public import Mott.Embedding

/-! Direct sum of all particle sectors and a coercive bound uniform in the states. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

def pot (n : ℕ) : ℝ := (n:ℝ) * ((n:ℝ) - 1) / 2
def repulse (L : ℕ) : Ops L := ∑ x, atSite x pot
def gas (T : Rates L) : Ops L := repulse L - ∑ x, ∑ y, T x y • (c x * b y)

theorem repulse_occ (m : Fock L N) :
    repulse L (ket (occ m)) = pairs m • ket (occ m) := by
  simp only [repulse,LinearMap.sum_apply,at_ket,← sum_smul,pot,← sum_div,pairs]

theorem repulse_put (v : Fock L N → ℝ) :
    repulse L (put v) = put (diagonal pairs *ᵥ v) := by
  simp only [put,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul,repulse_occ,
    mulVec_diagonal,smul_smul,mul_comm]

theorem gas_put (T : Rates L) (v : Fock L N → ℝ) :
    gas T (put v) = put (canon T N *ᵥ v) := by
  simp only [gas,canon,LinearMap.sub_apply,repulse_put,LinearMap.sum_apply,
    LinearMap.smul_apply,mul_apply_eq_comp,put_hop,sub_mulVec,sum_mulVec,smul_mulVec,
    map_sub,map_sum,map_smul]

theorem repulse_dual (L : ℕ) : Dual (repulse L) (repulse L) := by
  apply Dual.sum
  exact fun _ _ => diag_dual _

theorem gas_dual {T : Rates L} (ht : ∀ x y, T x y = T y x) : Dual (gas T) (gas T) := by
  apply (repulse_dual L).sub
  conv_rhs => rw [sum_comm]
  apply Dual.sum
  intro x _
  apply Dual.sum
  intro y _
  rw [ht y x]
  exact ((bc x).flip.mul (bc y)).scale _

def Lower (A : Ops L) (e : ℝ) := ∀ v, e * ip v v ≤ ip v (A v)

/-- Exact sector decomposition of the form test. -/
theorem sectors (T : Rates L) (e : ℝ) :
    Lower (gas T) e ↔ ∀ (N : ℕ) (w : Fock L N → ℝ), e * (w ⬝ᵥ w) ≤ w ⬝ᵥ canon T N *ᵥ w := by
  constructor
  · intro h N w
    simpa only [gas_put,put_ip] using h (put w)
  intro h v
  conv_lhs => rhs; lhs; rw [split_vec v]
  conv_rhs => rhs; rw [split_vec v,map_sum]
  simp only [map_sum,LinearMap.sum_apply,gas_put,mul_sum]
  refine sum_le_sum fun N _ => ?_
  rw [put_get,ip_comm v,put_get,dotProduct_comm (canon T N *ᵥ get N v)]
  exact h N (get N v)

theorem mom (u : Fock L N → ℝ) (x y : Site L) :
    ip (b x (put u)) (b y (put u)) = C u x y := by
  rw [bc,put_hop,put_ip,C]

theorem mom_total (u : Fock L N → ℝ) :
    ∑ x, C u x x = N * (u ⬝ᵥ u) := by
  simp only [C,← dotProduct_sum,← sum_mulVec,number_total,smul_mulVec,one_mulVec,dotProduct_smul,
    smul_eq_mul]

theorem mom_nn (u : Fock L N → ℝ) (x : Site L) : 0 ≤ C u x x := by
  rw [← mom]; exact pos _

theorem mom_bound (u : Fock L N → ℝ) (x y : Site L) :
    |C u x y| ≤ (C u x x + C u y y) / 2 := by
  simp only [← mom]
  generalize b x (put u) = v
  generalize b y (put u) = w
  have hp := pos (v + w)
  have hn := pos (v - w)
  simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,ip_comm w v] at hp hn
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem kinetic_bound {T : Rates L} (ht : ∀ x y, T x y = T y x)
    {D : ℝ} (hD : ∀ x, ∑ y, |T x y| ≤ D) (u : Fock L N → ℝ) :
    ∑ x, ∑ y, T x y * C u x y ≤ D * (N * (u ⬝ᵥ u)) := by
  let a := fun x y => |T x y| * C u x x
  have he : ∑ x, ∑ y, a x y ≤ D * (N * (u ⬝ᵥ u)) := by
    rw [← mom_total,mul_sum]
    exact sum_le_sum fun x _ => by
      unfold a; rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hD x) (mom_nn _ _)
  refine le_trans (b := ∑ x, ∑ y, (a x y + a y x)/2) ?_ ?_
  · refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    have hh := mul_le_mul_of_nonneg_left (mom_bound u x y) (abs_nonneg (T x y))
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    unfold a; rw [ht y x]
    linarith only [hh]
  simp only [← sum_div,sum_add_distrib]
  rw [sum_comm (f := fun x y => a y x)]
  linarith

theorem potential_bound (D : ℝ) (m : Fock L N) :
    (D+1)*N - volume L * (D+2)^2 ≤ pairs m := by
  have h (x : Site L) :
      (D+1) * (occ m x:ℝ) - (D+2)^2 ≤ pot (occ m x) := by
    unfold pot
    nlinarith [sq_nonneg ((occ m x:ℝ) - (D+3/2)),sq_nonneg (D+5/2:ℝ)]
  have hh := sum_le_sum (s := univ) fun i _ => h i
  simp only [sum_sub_distrib,← mul_sum,← Nat.cast_sum,occupation_sum,sum_const,card_univ,
    nsmul_eq_mul,pot,← sum_div] at hh
  exact hh

theorem coercive {T : Rates L} (ht : ∀ x y, T x y = T y x) {D : ℝ}
    (hD : ∀ x, ∑ y, |T x y| ≤ D) (u : Fock L N → ℝ) :
    ((N:ℝ) - volume L * (D+2)^2) * (u ⬝ᵥ u) ≤ u ⬝ᵥ canon T N *ᵥ u := by
  have h : ((D+1)*N - volume L * (D+2)^2) * (u ⬝ᵥ u) ≤ u ⬝ᵥ diagonal pairs *ᵥ u := by
    rw [dotProduct,dotProduct,mul_sum]
    refine sum_le_sum fun m _ => ?_
    rw [mulVec_diagonal,mul_left_comm (u m)]
    exact mul_le_mul_of_nonneg_right (potential_bound D m) (mul_self_nonneg _)
  simp only [canon,sub_mulVec,dotProduct_sub,sum_mulVec,dotProduct_sum,smul_mulVec,
    dotProduct_smul,smul_eq_mul]
  have hk := kinetic_bound ht hD u
  unfold C at hk
  linarith only [hk,h]

def corr (v : Vec L) (x y : Site L) : ℝ := ip (b x v) (b y v)

structure MinState (A : Ops L) (f : ℝ) (u : Vec L) : Prop where
  floor : Lower A f
  eigen : A u = f • u
  unit : ip u u = 1
  nn : 0 ≤ u
  four : ∀ x y z w : Site L, ip (c x (b y u)) (c z (b w u)) ≤
    corr u x y * corr u z w + (corr u z x + sameSite x z) * corr u y w

theorem attain (a : ℕ → ℝ) (B : ℝ) (h : ∀ n, n - B ≤ a n) :
    ∃ k : ℕ, ∀ n, a k ≤ a n := by
  obtain ⟨m,hm⟩ := exists_nat_gt (a 0 + B)
  obtain ⟨k,_,hk⟩ := exists_min_image (range (m+1)) a (by simp)
  refine ⟨k, fun n => ?_⟩
  by_cases hn : n < m+1
  · exact hk n (mem_range.mpr hn)
  have he : (m:ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
  exact (hk 0 (by simp)).trans (by linarith [h n])

/-- The all-sector variational minimum is a normalized positive state satisfying the repulsive four-point inequality (`C1`). -/
theorem grand {T : Rates L} (ht : ∀ x y, x ≠ y → 0 ≤ T x y)
    (hs : ∀ x y, T x y = T y x) :
    ∃ f : ℝ, ∃ u : Vec L, MinState (gas T) f u := by
  choose d v hv using canonical ht hs
  obtain ⟨x,_,hx⟩ := exists_max_image univ (fun x => ∑ y, |T x y|) univ_nonempty
  let D := ∑ y, |T x y|
  have hd (n : ℕ) : n - volume L * (D+2)^2 ≤ d n := by
    have hh := coercive hs (D := D) (fun i => hx i (mem_univ _)) (v n)
    rw [(hv n).2.1,dotProduct_smul,smul_eq_mul,(hv n).2.2.1,mul_one,mul_one] at hh
    exact hh
  obtain ⟨k,hk⟩ := attain d _ hd
  obtain ⟨_,he,hu,hp,hc⟩ := hv k
  refine ⟨d k,put (v k),(sectors T _).mpr ?_,?_,?_,put_nn hp,?_⟩
  · intro n w
    have hn : 0 ≤ w ⬝ᵥ w := by rw [← put_ip]; exact pos _
    exact (mul_le_mul_of_nonneg_right (hk n) hn).trans ((hv n).1 w)
  · rw [gas_put,he,map_smul]
  · rw [put_ip,hu]
  intro i j a b'
  simp only [put_hop,put_ip,corr,mom]
  exact C1 hu hc i j a b'

end Mott.Gas
