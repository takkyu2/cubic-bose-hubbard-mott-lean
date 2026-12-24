module

public import Mott.OrderOps

/-! The local first commutator, and the sign of all off-site second commutators. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

variable {x y : Site L} {η : ℝ} {T : Rates L}

theorem bracket_add2 (A B D : Ops L) : bracket A (B+D) = bracket A B + bracket A D := by
  rw [bracket_flip A (B+D),bracket_add,bracket_flip B,bracket_flip D]; abel

theorem bracket_sub2 (A B D : Ops L) : bracket A (B-D) = bracket A B - bracket A D := by
  rw [bracket_flip A (B-D),bracket_sub,bracket_flip B,bracket_flip D]; abel

theorem bracket_scale2 (A : Ops L) (t : ℝ) (B : Ops L) :
    bracket A (t • B) = t • bracket A B := by
  apply LinearMap.ext; intro v
  simp only [bracket,LinearMap.sub_apply,LinearMap.smul_apply,mul_apply_eq_comp,map_smul,smul_sub]

theorem bracket_mul2 (A B D : Ops L) : bracket A (B*D) = bracket A B * D + B * bracket A D := by
  apply LinearMap.ext; intro v
  simp only [bracket,LinearMap.sub_apply,LinearMap.add_apply,mul_apply_eq_comp,map_sub]; abel

theorem bracket_sum2 {ι : Type} (A : Ops L) (S : Finset ι) (f : ι → Ops L) :
    bracket A (∑ i ∈ S, f i) = ∑ i ∈ S, bracket A (f i) := by
  apply LinearMap.ext; intro v
  simp only [bracket,LinearMap.sub_apply,LinearMap.sum_apply,mul_apply_eq_comp,map_sum,sum_sub_distrib]

theorem down_comm (h : x ≠ y) (η : ℝ) (f : ℕ → ℕ) (a : ℕ → ℝ) :
    Commute (down x η) (gate y f a) := by
  unfold down b lower r unitOp
  exact (gate_comm h _ _ _ _).add_left ((gate_comm h _ _ _ _).smul_left _)

theorem down_site (h : x ≠ y) (η : ℝ) (a : ℕ → ℝ) :
    Commute (down x η) (atSite y a) := by
  unfold down b lower r unitOp
  exact (site_gate h.symm _ _ _).symm.add_left ((site_gate h.symm _ _ _).symm.smul_left _)

theorem down_away (T : Rates L) (x : Site L) (η : ℝ) (a : Site L → Ops L)
    (h : ∀ y, y ≠ x → Commute (down x η) (a y)) :
    bracket (down x η) (around T x a) = 0 := by
  rw [around,bracket_sum2]
  exact sum_eq_zero fun y hy => by
    rw [bracket_scale2,bracket_zero (h y (mem_away.mp hy)),smul_zero]

theorem down_away_pos (ht : ∀ x y, x ≠ y → 0 ≤ T x y) (x y : Site L)
    (η : ℝ) (a : Site L → Ops L) (h : ∀ z, x ≠ z → Commute (down x η) (a z))
    (hp : Positive (bracket (down x η) (a x))) :
    Positive (bracket (down x η) (around T y a)) := by
  rw [around,bracket_sum2]
  intro w hw
  rw [LinearMap.sum_apply]
  refine sum_nonneg fun z hz => ?_
  rw [bracket_scale2,LinearMap.smul_apply]
  apply smul_nonneg (ht _ _ (mem_away.mp hz).symm)
  by_cases he : x = z
  · rw [← he]; exact hp hw
  rw [bracket_zero (h _ he),LinearMap.zero_apply]

def drive (T : Rates L) (x : Site L) (η : ℝ) :=
  c x * num x - (balance x η * around T x c + η • (jump2 x * around T x b))

theorem drive_eq (ht : ∀ x y, T x y = T y x) (x : Site L) (η : ℝ) :
    shift (gas T) (up x η) (T x x) = drive T x η := by
  rw [shift_up,shift_c ht,shift_s ht]
  apply LinearMap.ext; intro v
  simp only [drive,balance,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,
    LinearMap.neg_apply,mul_apply_eq_comp,one_apply_eq_self,smul_neg,smul_add]
  abel

theorem comm_jump (h : x ≠ y) (η : ℝ) : Commute (down x η) (jump2 y) := by
  unfold jump2 unitOp; exact (down_comm h _ _ _).smul_right _

theorem comm_balance (h : x ≠ y) (η : ℝ) : Commute (down x η) (balance y η) := by
  apply Commute.add_right (Commute.one_right _)
  apply Commute.smul_right
  unfold gapOp unitOp
  have he : bracket (down x η) (gapOp y) = 0 := by
    rw [gapOp,unitOp,unitOp,bracket_sub2,bracket_zero (down_comm h _ _ _),
      bracket_zero (down_comm h _ _ _)]
    abel
  exact sub_eq_zero.mp he

/-- The mixed double commutators from distinct sites enter with favorable sign. -/
theorem drive_off (h : x ≠ y) (ht : ∀ x y, x ≠ y → 0 ≤ T x y)
    (he : 0 ≤ η) (he' : η ≤ 1) {u : Vec L} (hu : 0 ≤ u) :
    ip u (bracket (down x η) (drive T y η) u) ≤ 0 := by
  have hc : Commute (down x η) (c y * num y) := by
    unfold c raise num; exact (down_comm h _ _ _).mul_right (down_site h _ _)
  have hx := down_away_pos ht x y η b
    (by intro i hi; unfold b lower; apply down_comm hi)
    (by rw [br_db]; exact (back_pos _).scale he)
  have hy := down_away_pos ht x y η c
    (by intro i hi; unfold c raise; apply down_comm hi)
    (by rw [br_dc]; exact balance_pos _ he he')
  rw [drive,bracket_sub2,bracket_zero hc,bracket_add2,bracket_scale2,
    bracket_mul2,bracket_mul2,bracket_zero (comm_balance h η),bracket_zero (comm_jump h η),
    zero_mul,zero_mul,zero_add,zero_add,LinearMap.sub_apply,LinearMap.zero_apply,
    map_sub,map_zero,sub_nonpos]
  exact ip_nn hu (((balance_pos _ he he').mul hy).add (((jump_pos _).mul hx).scale he) hu)

theorem drive_same (T : Rates L) (x : Site L) (η : ℝ) :
    bracket (down x η) (drive T x η) = bracket (down x η) (c x * num x) -
      (bracket (down x η) (balance x η) * around T x c +
        η • (bracket (down x η) (jump2 x) * around T x b)) := by
  have hc := down_away T x η c (by intro i hi; unfold c raise; apply down_comm hi.symm)
  have hb := down_away T x η b (by intro i hi; unfold b lower; apply down_comm hi.symm)
  rw [drive,bracket_sub2,bracket_add2,bracket_scale2,bracket_mul2 _ (balance x η),
    bracket_mul2 _ (jump2 x),hc,hb,mul_zero,mul_zero,add_zero,add_zero]

end Mott.Gas
