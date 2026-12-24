module

public import Mott.Ladder

/-! Two oriented lines as entrywise commutator inequalities on exact sectors. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott

variable {L N : ℕ}

abbrev Down (L N : ℕ) := Matrix (Fock L N) (Fock L (N+1)) ℝ

/-- Lower from one to zero. The complement lowers from any height at least two. -/
def hole (N : ℕ) (x : Site L) : Down L N :=
  Matrix.of fun m n => if occ m x = 0 then ann N x m n else 0

def particle (N : ℕ) (x : Site L) : Down L N := ann N x - hole N x

def incident (N : ℕ) (x : Site L) : Down L N :=
  ∑ j, (ann N (x + step L j) + ann N (x - step L j))

def jump (g : ℝ) (A : Down L N) : Down L N :=
  A * H L (N+1) g - H L N g * A

theorem hole_le (x : Site L) (m : Fock L N) (n : Fock L (N+1)) :
    hole N x m n ≤ ann N x m n := by
  rw [hole, of_apply]
  split
  · exact le_rfl
  · exact ann_nonneg _ _ _

theorem hole_nonneg (x : Site L) (m : Fock L N) (n : Fock L (N+1)) :
    0 ≤ hole N x m n := by
  rw [hole, of_apply]
  split
  · exact ann_nonneg _ _ _
  · exact le_rfl

theorem particle_nonneg (x : Site L) (m : Fock L N) (n : Fock L (N+1)) :
    0 ≤ particle N x m n :=
  sub_nonneg.mpr (hole_le _ _ _)

theorem split_ann (N : ℕ) (x : Site L) : particle N x + hole N x = ann N x :=
  sub_add_cancel _ _

theorem hop_ann_same (N : ℕ) (x y : Site L) :
    hop N x y * ann N x = hop N x x * ann N y := by
  cases N with
  | zero => rw [hop_zero,hop_zero,Matrix.zero_mul,Matrix.zero_mul]
  | succ N => rw [← cre_ann, ← cre_ann, Matrix.mul_assoc, Matrix.mul_assoc, ann_ann N y x]

theorem hop_occ {a b x : Site L} {m n : Fock L N} (h : hop N a b m n ≠ 0) :
    occ m x + (if x = b then 1 else 0) = occ n x + (if x = a then 1 else 0) := by
  have ha : occ m a ≠ 0 := fun he => h (hop_empty _ _ _ he _)
  have hn := occ_pos_cons ha
  cases N with
  | zero => omega
  | succ N =>
    obtain ⟨s,rfl⟩ := occ_extract _ ha
    have he : n = b ::ₛ s := by_contra fun hh => h (ladder_other a b s n hh)
    rw [he]
    simp only [occ, Sym.coe_cons, Multiset.count_cons]
    omega

theorem hop_hole (N : ℕ) (a b x : Site L) (m : Fock L N) (n : Fock L (N+1)) :
    (hop N a b * hole N x) m n - (hole N x * hop (N+1) a b) m n ≤
      sameSite x a * ann N b m n := by
  have hle : (hop N a b * hole N x) m n ≤ (hop N a b * ann N x) m n :=
    sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hole_le _ _ _) (hop_nonneg _ _ _ _)
  have hnn : 0 ≤ sameSite x a * ann N b m n :=
    mul_nonneg (by unfold sameSite; split <;> simp) (ann_nonneg _ _ _)
  by_cases he : occ m x = 0
  · have hz : (hole N x * hop (N+1) a b) m n = (ann N x * hop (N+1) a b) m n := by
      simp [Matrix.mul_apply,hole,he]
    rw [hz,ann_hop,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    linarith only [hle, hnn]
  refine (sub_le_self _ (show 0 ≤ (hole N x * hop (N+1) a b) m n from
    sum_nonneg fun _ _ => mul_nonneg (hole_nonneg _ _ _) (hop_nonneg _ _ _ _))).trans ?_
  by_cases hx : x = a ∧ occ m x = 1
  · obtain ⟨rfl, hm⟩ := hx
    rw [hop_ann_same,number,diagonal_mul,hm,Nat.cast_one,one_mul] at hle
    simpa [sameSite] using hle
  have hz : (hop N a b * hole N x) m n = 0 := by
    rw [Matrix.mul_apply]
    apply sum_eq_zero
    intro k _
    by_cases hk : hop N a b m k = 0
    · rw [hk,zero_mul]
    have ho := hop_occ (x := x) hk
    have hne : occ k x ≠ 0 := by
      intro hh
      rw [hh, zero_add] at ho
      by_cases hxa : x = a
      · rw [ite_eq_left hxa] at ho
        apply hx
        exact ⟨hxa, Nat.le_antisymm ((Nat.le_add_right _ _).trans ho.le)
          (Nat.one_le_iff_ne_zero.mpr he)⟩
      · rw [ite_eq_right hxa] at ho
        exact he (Nat.eq_zero_of_add_eq_zero_right ho)
    simp [hole,hne]
  exact hz.trans_le hnn

theorem dia_hole (N : ℕ) (x : Site L) (j : Axis) (m : Fock L N) (n : Fock L (N+1)) :
    (dia L N j * hole N x) m n - (hole N x * dia L (N+1) j) m n ≤
      (ann N (x + step L j) + ann N (x - step L j)) m n := by
  have hf := sum_le_sum (s := univ) fun a _ => hop_hole N a (a + step L j) x m n
  have hb := sum_le_sum (s := univ) fun a _ => hop_hole N (a + step L j) a x m n
  have he : (∑ a, sameSite x (a + step L j) * ann N a m n) =
      ann N (x - step L j) m n := by
    rw [Fintype.sum_eq_single (x - step L j)]
    · simp [sameSite]
    intro a ha
    have hx : x ≠ a + step L j := fun h => ha (eq_sub_of_add_eq h.symm)
    simp [sameSite,hx]
  rw [he] at hb
  simp only [sameSite,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true] at hf
  simp only [sum_sub_distrib] at hf hb
  simp only [dia, forward, transpose_sum, hop_transpose, Matrix.add_mul,
    Matrix.mul_add, Matrix.mul_sum, Matrix.sum_mul, Matrix.add_apply, Matrix.sum_apply]
  linarith only [hf,hb]

theorem line_hole (g : ℝ) (x : Site L) (m : Fock L N) (n : Fock L (N+1)) :
    jump g (hole N x) m n ≤ incident N x m n := by
  have hd : hole N x m n * (g * pairs n) = (g * pairs m) * hole N x m n := by
    by_cases he : occ m x = 0
    · by_cases hn : x ::ₛ m = n
      · subst n
        rw [pairs_cons,he,Nat.cast_zero,add_zero,mul_comm]
      · simp [hole,ann,hn]
    · simp [hole,he]
  have hb := sum_le_sum (s := univ) fun j _ => dia_hole N x j m n
  rw [sum_sub_distrib] at hb
  simp only [jump,H,incident,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_apply,mul_diagonal,
    diagonal_mul,Matrix.mul_sum,Matrix.sum_mul, Matrix.sum_apply,hd]
  linarith only [hb]

theorem jump_ann (N : ℕ) (g : ℝ) (x : Site L) :
    jump g (ann N x) = g • (hop N x x * ann N x) - incident N x := by
  have hd : ann N x * diagonal (fun m : Fock L (N+1) => g * pairs m) -
      diagonal (fun m : Fock L N => g * pairs m) * ann N x = g • (hop N x x * ann N x) := by
    ext m n
    rw [number, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      mul_diagonal, diagonal_mul, diagonal_mul]
    by_cases he : x ::ₛ m = n
    · subst n; rw [pairs_cons]; ring
    simp [ann,he]
  rw [jump,H,H, Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_sum, Matrix.sum_mul,← hd]
  simp only [ann_dia, sum_add_distrib, incident]
  abel

theorem line_particle {g : ℝ} (hg : 0 ≤ g) (x : Site L)
    (m : Fock L N) (n : Fock L (N+1)) :
    g * particle N x m n - 2 * incident N x m n ≤ jump g (particle N x) m n := by
  have he : jump g (particle N x) = jump g (ann N x) - jump g (hole N x) := by
    simp only [particle,jump,Matrix.sub_mul,Matrix.mul_sub]
    abel
  have hn : particle N x m n ≤ (occ m x : ℝ) * ann N x m n := by
    by_cases hx : occ m x = 0
    · simp [particle,hole,hx]
    have h : (1:ℝ) ≤ occ m x := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hx
    simpa [particle,hole,hx] using le_mul_of_one_le_left (ann_nonneg x m n) h
  rw [he,jump_ann,Matrix.sub_apply,Matrix.sub_apply,Matrix.smul_apply,
    smul_eq_mul,number,diagonal_mul]
  linarith only [line_hole g x m n, mul_le_mul_of_nonneg_left hn hg]

end Mott
