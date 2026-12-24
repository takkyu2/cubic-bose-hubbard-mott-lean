module

public import Mott.Canonical

/-! Finite-support grand-canonical states, their pairing, and algebraic adjoints. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

/-- Occupations are unrestricted. A trial vector only needs finite support. -/
abbrev Config (L : ℕ) := Site L → ℕ
abbrev Vec (L : ℕ) := Config L →₀ ℝ
abbrev Ops (L : ℕ) := Module.End ℝ (Vec L)

def ket (s : Config L) : Vec L := Finsupp.single s 1
def act (a : Config L → Vec L) : Ops L := Finsupp.linearCombination ℝ a

@[simp] theorem ket_apply (s t : Config L) : ket s t = if s = t then 1 else 0 :=
  Finsupp.single_apply

@[simp] theorem act_ket (a : Config L → Vec L) (s : Config L) : act a (ket s) = a s := by
  rw [act,ket,Finsupp.linearCombination_single,one_smul]

theorem decompose (v : Vec L) : v = ∑ s ∈ v.support, v s • ket s := by
  simp only [ket,Finsupp.smul_single,smul_eq_mul,mul_one]
  exact (Finsupp.sum_single v).symm

theorem on_ket {A B : Ops L} (h : ∀ s, A (ket s) = B (ket s)) : A = B := by
  apply LinearMap.ext
  intro v
  rw [decompose v]
  simp only [map_sum,map_smul,h]

theorem pos_ket {A : Ops L} (h : ∀ s, 0 ≤ A (ket s)) {u : Vec L} (hu : 0 ≤ u) : 0 ≤ A u := by
  rw [decompose u,map_sum]
  exact sum_nonneg fun s _ => by rw [map_smul]; exact smul_nonneg (hu s) (h s)

theorem ket_nn (s : Config L) : 0 ≤ ket s := by
  intro t; simp only [Finsupp.zero_apply,ket_apply]; split <;> norm_num

def ip : Vec L →ₗ[ℝ] Vec L →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ Finsupp.lapply

@[simp] theorem ip_ket (s : Config L) (v : Vec L) : ip (ket s) v = v s := by
  rw [ip,ket,Finsupp.linearCombination_single,one_smul]
  rfl

theorem ip_sum (u v : Vec L) : ip u v = ∑ s ∈ u.support, u s * v s := by
  conv_lhs => rw [decompose u]
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,ip_ket]

theorem ip_comm (u v : Vec L) : ip u v = ip v u := by
  rw [decompose u,decompose v]
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,ip_ket,
    ket_apply,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun t _ => sum_congr rfl fun s _ => by
    by_cases h : t = s
    · simp [h,mul_comm]
    simp [h,Ne.symm h]

@[simp] theorem ket_ip (s : Config L) (v : Vec L) : ip v (ket s) = v s := by
  rw [ip_comm,ip_ket]

theorem ip_nn {v w : Vec L} (hv : 0 ≤ v) (hw : 0 ≤ w) : 0 ≤ ip v w := by
  rw [ip_sum]
  exact sum_nonneg fun s _ => mul_nonneg (hv s) (hw s)

theorem pos (v : Vec L) : 0 ≤ ip v v := by
  rw [ip_sum]
  exact sum_nonneg fun s _ => mul_self_nonneg _

theorem definite {v : Vec L} (h : ip v v = 0) : v = 0 := by
  rw [ip_sum] at h
  ext s
  by_contra hh
  have hs := (sum_eq_zero_iff_of_nonneg (fun s _ => mul_self_nonneg (v s))).mp h s
    (Finsupp.mem_support_iff.mpr hh)
  exact (mul_self_pos.mpr hh).ne' hs

theorem ip_ext {u v : Vec L} (h : ∀ w, ip w u = ip w v) : u = v := by
  ext s; simpa using h (ket s)

theorem schwarz_sq (u v : Vec L) : (ip u v)^2 ≤ ip u u * ip v v := by
  rcases (pos u).eq_or_lt with h|h
  · rw [definite h.symm]; simp
  have hh := pos (ip u u • v - ip u v • u)
  simp only [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,ip_comm v u] at hh
  apply (mul_le_mul_iff_right₀ h).mp
  linarith only [hh]

theorem schwarz (u v : Vec L) : ip u v ≤ Real.sqrt (ip u u) * Real.sqrt (ip v v) := by
  rw [← Real.sqrt_mul (pos u)]
  exact Real.le_sqrt_of_sq_le (schwarz_sq u v)

/-- Algebraic adjoints on the common invariant domain of trial vectors. -/
def Dual (A B : Ops L) : Prop := ∀ u v, ip (A u) v = ip u (B v)

theorem Dual.basis {A B : Ops L}
    (h : ∀ s t, A (ket s) t = B (ket t) s) : Dual A B := by
  intro u v
  rw [decompose u,decompose v]
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,ket_ip,ip_ket,h]

theorem Dual.flip {A B : Ops L} (h : Dual A B) : Dual B A := by
  intro v u; rw [ip_comm,← h,ip_comm]

theorem Dual.mul {A B C D : Ops L} (h : Dual A B) (k : Dual C D) :
    Dual (A * C) (D * B) := by
  intro u v; simp only [mul_apply_eq_comp,h _ _,k _ _]

theorem Dual.sum {ι : Type} {A B : ι → Ops L} (S : Finset ι)
    (h : ∀ i ∈ S, Dual (A i) (B i)) :
    Dual (∑ i ∈ S, A i) (∑ i ∈ S, B i) := by
  intro u v; simp only [LinearMap.sum_apply,map_sum]
  exact sum_congr rfl fun i hi => h i hi _ _

theorem Dual.sub {A B C D : Ops L} (h : Dual A B) (k : Dual C D) :
    Dual (A - C) (B - D) := by
  intro u v; simp only [LinearMap.sub_apply,map_sub,h _ _,k _ _]

theorem Dual.add {A B C D : Ops L} (h : Dual A B) (k : Dual C D) :
    Dual (A + C) (B + D) := by
  intro u v; simp only [LinearMap.add_apply,map_add,h _ _,k _ _]

theorem Dual.scale {A B : Ops L} (h : Dual A B) (c : ℝ) :
    Dual (c • A) (c • B) := by
  intro u v; simp only [LinearMap.smul_apply,map_smul,h _ _]

end Mott.Gas
