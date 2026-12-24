module

public import Mott.SiteGain

/-! Sum the ordered local gains and identify the exact remaining rank-one cost. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

def total (S : Finset (Site L)) (t : ℝ) (f : Site L → Site L → ℝ) :=
  t^2 * ∑ i ∈ S, ∑ j ∈ S, f i j

def sumDown (S : Finset (Site L)) (t η : ℝ) := gather S t (fun i => down i η)
def sumUp (S : Finset (Site L)) (t η : ℝ) := gather S t (fun i => up i η)

def sumQ (S : Finset (Site L)) (t η q : ℝ) :=
  Q (sumDown S t η) (sumUp S t η) (gather S t r) (gather S t s) q

variable {S P : Finset (Site L)} {T : Rates L} {t η q μ e f lam : ℝ} {v w : Vec L}

theorem sum_dual (S : Finset (Site L)) (t η : ℝ) :
    Dual (sumDown S t η) (sumUp S t η) := gather_dual _ _ fun _ => down_up _ _

theorem source_sum (S : Finset (Site L)) (t η q : ℝ) (v : Vec L) :
    source (gather S t b) (sumDown S t η) (sumUp S t η) (gather S t s) v q =
      total S t (localSource v η q) := by
  simp only [source,sumDown,sumUp,bilinear,gather_ip,total,localSource,← mul_sum,sum_add_distrib]
  ring

theorem Q_sum (S : Finset (Site L)) (t η q : ℝ) (v w : Vec L) :
    ip v (sumQ S t η q w) = total S t (fun i j => ip v (localQ η q i j w)) := by
  simp only [sumQ,Q,sumDown,sumUp,LinearMap.add_apply,LinearMap.smul_apply,
    map_add,map_smul,smul_eq_mul,mul_apply_eq_comp,bilinear,total,localQ,
    sum_add_distrib,← mul_sum]
  ring

theorem bracket_pair (S : Finset (Site L)) (t : ℝ) (a d : Site L → Ops L) (v : Vec L) :
    ip v (bracket (gather S t a) (gather S t d) v) =
      total S t (fun i j => ip v (bracket (a i) (d j) v)) := by
  simp only [gather,bracket_scale,bracket_scale2,bracket_sum,bracket_sum2,
    LinearMap.sum_apply,LinearMap.smul_apply,map_smul,map_sum,smul_eq_mul,total]
  rw [← mul_sum,← mul_assoc,← sq,sum_comm]

theorem shift_sum (H : Ops L) (μ : ℝ) (S : Finset (Site L)) (t : ℝ) (a : Site L → Ops L) :
    shift H (gather S t a) μ = gather S t (fun i => shift H (a i) μ) := by
  apply LinearMap.ext; intro u
  simp only [shift,gather,bracket_scale2,bracket_sum2,LinearMap.add_apply,
    LinearMap.smul_apply,LinearMap.sum_apply,sum_add_distrib,smul_add,smul_sum,smul_comm μ t]

theorem drive_sum (ht : ∀ x y, T x y = T y x) (hn : ∀ i ∈ S, T i i = μ) (t η : ℝ) :
    shift (gas T) (sumUp S t η) μ = gather S t (fun i => drive T i η) := by
  rw [sumUp,shift_sum,gather,gather]
  congr 1
  exact sum_congr rfl fun i hi => by rw [← hn i hi,drive_eq ht]

theorem shift_pair (H : Ops L) (S : Finset (Site L)) (t η q μ : ℝ) :
    shift H (sumUp S t (η+q/2)) μ =
      shift H (sumUp S t η) μ + (q/2) • shift H (gather S t s) μ := by
  simp only [sumUp,shift_sum]
  simp only [gather,shift_up,add_smul,sum_add_distrib,← smul_sum,
    smul_add,smul_comm (q/2) t]
  abel

theorem expense_sum (ht : ∀ x y, T x y = T y x) (hn : ∀ i ∈ S, T i i = μ)
    (t η q : ℝ) (v : Vec L) :
    ip v (expense (gas T) (sumDown S t η) (sumUp S t η)
      (gather S t r) (gather S t s) μ q v) = total S t (mixedCost T v η q) := by
  have he := congrArg (fun K : Ops L => ip v (gather S t r (K v)))
    (shift_pair (gas T) S t η q μ)
  rw [drive_sum ht hn,drive_sum ht hn] at he
  simp only [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,smul_eq_mul] at he
  rw [expense,LinearMap.add_apply,LinearMap.add_apply,LinearMap.add_apply,
    map_add,map_add,map_add,LinearMap.smul_apply,LinearMap.smul_apply,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,mul_apply_eq_comp,mul_apply_eq_comp,mul_apply_eq_comp,
    ← sum_dual,drive_sum ht hn]
  have hh :
      2*q*ip v (gather S t r (gather S t (fun i => drive T i η) v)) +
        q^2*ip v (gather S t r (shift (gas T) (gather S t s) μ v)) =
      2*q * ip v (gather S t r (gather S t (fun i => drive T i (η+q/2)) v)) := by
    rw [he]; ring
  rw [add_assoc,hh,sumDown,bracket_pair,gather_ip,bilinear]
  simp only [total,mixedCost,sum_add_distrib,← mul_sum]
  ring

theorem gain_sum (ht : ∀ x y, T x y = T y x) (hn : ∀ i ∈ S, T i i = μ)
    (he : gas T v = f • v + lam • w) (t η q e : ℝ) :
    profit (gas T) (gather S t b) v (sumUp S t η v + q • gather S t s v)
      (sumDown S t η v) f μ e =
      total S t (gain T v η q e) - lam*ip v (sumQ S t η q w) := by
  rw [profit_identity (gas_dual ht) (sum_dual _ _ _) (gather_dual S t rs) he,
    source_sum,expense_sum ht hn]
  change _ - _ - e*ip v (sumQ S t η q v) - lam*ip v (sumQ S t η q w) = _
  rw [Q_sum S t η q v v]
  simp only [total,gain,sum_sub_distrib,← mul_sum]
  ring

end Mott.Gas
