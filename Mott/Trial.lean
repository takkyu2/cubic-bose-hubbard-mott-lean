module

public import Mott.Units

/-! Exact matrix elements of the three local components of the variational state. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

def Remote (x : Site L) (A : Ops L) : Prop := ∀ i v, A (slot x i v) = slot x i (A v)

variable {x : Site L} {A B D : Ops L} {v u a d : Vec L}

theorem Remote.empty (h : Remote x A) (hu : EmptyAt x u) : EmptyAt x (A u) := by
  rw [EmptyAt,← h,hu]

theorem Remote.add (h : Remote x A) (k : Remote x B) : Remote x (A+B) := by
  intro i z; simp only [LinearMap.add_apply,h _ _,k _ _,map_add]

theorem Remote.scale (h : Remote x A) (r : ℝ) : Remote x (r • A) := by
  intro i z; simp only [LinearMap.smul_apply,h _ _,map_smul]

theorem Remote.gathered {S : Finset (Site L)} {f : Site L → Ops L}
    (hf : ∀ y ∈ S, Remote x (f y)) (r : ℝ) : Remote x (gather S r f) := by
  apply Remote.scale
  intro i z
  rw [LinearMap.sum_apply,LinearMap.sum_apply,map_sum]
  exact sum_congr rfl fun y hy => hf y hy i z

def tri (x : Site L) (a u d : Vec L) := slot x 0 a + slot x 1 u + slot x 2 d

theorem tri_ip {p q r : Vec L} (hp : EmptyAt x p) (hq : EmptyAt x q) (hr : EmptyAt x r) :
    ip (tri x a u d) (tri x p q r) = ip a p + ip u q + ip d r := by
  simp only [tri,map_add,LinearMap.add_apply,slot_IP hp,slot_IP hq,slot_IP hr]
  norm_num

theorem tri_flat (h : Remote x A) (ha : EmptyAt x a) (hu : EmptyAt x u) (hd : EmptyAt x d) :
    ip (tri x a u d) (A (tri x a u d)) = ip a (A a) + ip u (A u) + ip d (A d) := by
  have he : A (tri x a u d) = tri x (A a) (A u) (A d) := by
    simp only [tri,map_add,h _ _]
  rw [he,tri_ip (h.empty ha) (h.empty hu) (h.empty hd)]

theorem tri_diag (f : ℕ → ℝ) (ha : EmptyAt x a) (hu : EmptyAt x u) (hd : EmptyAt x d) :
    ip (tri x a u d) (atSite x f (tri x a u d)) =
      f 0 * ip a a + f 1 * ip u u + f 2 * ip d d := by
  have he : atSite x f (tri x a u d) = tri x (f 0 • a) (f 1 • u) (f 2 • d) := by
    simp only [tri,map_add,site_slot,map_smul]
  rw [he,tri_ip (ha.smul _) (hu.smul _) (hd.smul _)]
  simp only [map_smul,smul_eq_mul]

theorem tri_line (h : Remote x B) (ha : EmptyAt x a) (hu : EmptyAt x u) (hd : EmptyAt x d) :
    ip (b x (tri x a u d)) (B (tri x a u d)) =
      ip u (B a) + Real.sqrt 2 * ip d (B u) := by
  simp only [tri,map_add,LinearMap.add_apply,h _ _,b_slot,map_smul,LinearMap.smul_apply,
    smul_eq_mul,slot_IP (h.empty ha),slot_IP (h.empty hu),slot_IP (h.empty hd)]
  norm_num [amp]

theorem pair_line (hk : Dual B D) (x : Site L) (z : Vec L) :
    ip z ((c x * B + D * b x) z) = 2 * ip (b x z) (B z) := by
  rw [LinearMap.add_apply,map_add,mul_apply_eq_comp,mul_apply_eq_comp,← bc,← hk,ip_comm (B z)]
  ring

def normal (μ : ℝ) (n : ℕ) := pot n - μ*((n:ℝ)-1)

/-- Releasing the site reinstates its two-way hopping and its full local space. -/
def release (x : Site L) (H B D : Ops L) (μ ξ : ℝ) : Ops L :=
  H + atSite x (normal μ) - ξ • (c x * B + D * b x)

def cost (H : Ops L) (f μ : ℝ) (a d : Vec L) :=
  ip a (H a) + (μ-f)*ip a a + ip d (H d) + (1-μ-f)*ip d d

def profit (H B : Ops L) (v a d : Vec L) (f μ e : ℝ) :=
  2*(ip v (B a) + Real.sqrt 2 * ip d (B v)) - cost H f μ a d - e * (ip a a + ip d d)

theorem trial_eq {H : Ops L} (h : Remote x H) (hb : Remote x B) (hk : Dual B D)
    (ha : EmptyAt x a) (hv : EmptyAt x v) (hd : EmptyAt x d)
    (μ ξ f e : ℝ) (hn : ip v v = 1) :
    let z := tri x (ξ • a) v (ξ • d)
    ip z (release x H B D μ ξ z) - (f-e) * ip z z =
      ip v (H v) - f + e - ξ^2 * profit H B v a d f μ e := by
  dsimp only
  rw [release,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,map_sub,map_add,
    map_smul,smul_eq_mul,tri_flat h (ha.smul _) hv (hd.smul _),
    tri_diag _ (ha.smul _) hv (hd.smul _),pair_line hk,
    tri_line hb (ha.smul _) hv (hd.smul _),tri_ip (ha.smul _) hv (hd.smul _)]
  simp only [normal,pot,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,profit,cost,map_smul,
    LinearMap.smul_apply,smul_eq_mul,hn]
  ring

/-- Double-commutator variational test (`B5`) for any lower bound on the Hamiltonian after site release. -/
theorem B5 {H : Ops L} (h : Remote x H) (hb : Remote x B) (hk : Dual B D)
    (ha : EmptyAt x a) (hv : EmptyAt x v) (hd : EmptyAt x d) (hn : ip v v = 1)
    {μ ξ f e g W ℓ δ : ℝ} (he : e = ξ^2 * δ)
    (hc : ip v (H v) = f + ℓ * ξ^2 * W)
    (hp : ℓ * W + δ ≤ profit H B v a d f μ e)
    (hg : Lower (release x H B D μ ξ) g) : g ≤ f-e := by
  let z := tri x (ξ • a) v (ξ • d)
  have hz : 0 < ip z z := by
    unfold z; rw [tri_ip (ha.smul _) hv (hd.smul _),hn]
    linarith [pos (ξ • a), pos (ξ • d)]
  have hh := trial_eq h hb hk ha hv hd μ ξ f e hn
  change ip z _ - (f-e) * ip z z = _ at hh
  rw [hc] at hh
  apply (mul_le_mul_iff_left₀ hz).mp
  have ht := hg z
  have hi := mul_le_mul_of_nonneg_left hp (sq_nonneg ξ)
  linarith only [hh,ht,hi,he]

end Mott.Gas
