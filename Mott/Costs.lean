module

public import Mott.Dilation
public import Mott.Torus

/-! Log convexity in the physical up, down and pair rates. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Walk

open Kernel

structure Costs where
  xp : ℝ
  xm : ℝ
  both : ℝ
  hp : 0 < xp
  hm : 0 < xm
  hb : 0 ≤ both

namespace Costs

variable {C : Type} [DecidableEq C] {n : ℕ}
variable (a b : Costs) (x : Fin n → C)

def onCut (S : Done n) :=
  a.xp*(up S).card + a.xm*(down S).card + a.both*overlap x S

theorem onCut_pos {S : Done n} (hs : S.Nonempty) (hu : S ≠ univ) : 0 < a.onCut x S := by
  have hu' := a.hp
  have hd := a.hm
  have hb := a.hb
  rw [onCut]
  apply add_pos_of_pos_of_nonneg _ (by positivity)
  rcases crossed hs hu with h|h
  · have := Finset.card_pos.mpr h
    positivity
  have := Finset.card_pos.mpr h
  positivity

def clock (r : Rates) : Clock (Event n) where
  rate := a.onCut x
  edge := (balancedEvents r x).edge
  empty := by simp [onCut,overlap,up,down]
  full := by simp [onCut,overlap,up,down]
  positive _ := a.onCut_pos x
  nonneg := (balancedEvents r x).nonneg

def interpolate (t : Pair) : Costs where
  xp := t.mix a.xp b.xp
  xm := t.mix a.xm b.xm
  both := t.mix a.both b.both
  hp := (mul_pos (Real.rpow_pos_of_pos a.hp t.p)
    (Real.rpow_pos_of_pos b.hp t.q)).trans_le (t.amgm a.hp.le b.hp.le)
  hm := (mul_pos (Real.rpow_pos_of_pos a.hm t.p)
    (Real.rpow_pos_of_pos b.hm t.q)).trans_le (t.amgm a.hm.le b.hm.le)
  hb := (t.nonneg a.hb b.hb).trans (t.amgm a.hb b.hb)

theorem log_convex (t : Pair) (r : Rates) :
    ((a.interpolate b t).clock x r).value ≤ t.geo (a.clock x r).value (b.clock x r).value := by
  apply Clock.holder
  · intro S
    simp only [clock,interpolate,onCut,Pair.mix]
    exact le_of_eq (by ring)
  intro S i _
  exact (t.diag ((balancedEvents r x).nonneg S i)).ge

def standard (r : Rates) {G : ℝ} (hg : 0 < G) : Costs where
  xp := r.p / (10000:ℝ) * G
  xm := G - r.p / (10000:ℝ) * G
  both := r.γ / (10000:ℝ) * G
  hp := by have := r.pos; positivity
  hm := by
    have he : (r.p:ℝ) < 10000 := by exact_mod_cast r.lt
    nlinarith
  hb := by positivity

theorem standard_rate (r : Rates) {G : ℝ} (hg : 0 < G) (S : Done n) :
    (standard r hg).onCut x S = (G/6)*cutRate r x S := by
  simp only [standard,onCut,cutRate,rate,Nat.cast_add,Nat.cast_mul,Nat.cast_sub r.lt.le,
    Nat.cast_ofNat]
  ring

theorem standard_value {r : Rates} (hr : 0 < r.β) (hx : Proper x) {G : ℝ} (hg : 0 < G) :
    ((standard r hg).clock x r).value = (6/G)^n * integral r x := by
  let h : 0 < G/6 := by positivity
  apply Eq.trans (Clock.ext_val ((standard r hg).clock x r) (B := (balancedEvents r x).dilate h)
    (standard_rate x r hg) (fun _ _ _ => rfl))
  rw [Clock.dilate_value,balanced_integral hr hx]
  simp [Event,show (1:ℝ)/(G/6)=6/G by ring]

theorem standard_mass {r : Rates} (hr : 0 < r.β) {G : ℝ} (hg : 0 < G) (w : Word) :
    (6:ℝ)^w.length * ((standard r hg).clock (path w.length w) r).value = mass r G w := by
  rw [standard_value _ hr (path_proper (by omega)),← mul_assoc,← mul_pow,
    show (6:ℝ)*(6/G)=36/G by ring]
  rfl

def expense (r : Rates) (w : Word) :=
  (6:ℝ)^w.length * (a.clock (path w.length w) r).value

theorem interpolate_le (t : Pair) (r : Rates) (w : Word) :
    (a.interpolate b t).expense r w ≤ t.mix (a.expense r w) (b.expense r w) := by
  rw [expense,expense,expense]
  apply le_trans (mul_le_mul_of_nonneg_left ((log_convex a b _ t r).trans
    (t.amgm (Clock.value_nn _) (Clock.value_nn _))) (by positivity))
  unfold Pair.mix
  exact le_of_eq (by ring)

end Costs

open Kernel

theorem avg_mix (t : Pair) (f h : Dir → ℝ) :
    avg (fun i => t.mix (f i) (h i)) = t.mix (avg f) (avg h) := by
  simp only [avg,Pair.mix,sum_add_distrib,← mul_sum]
  ring

theorem fill_mix (t : Pair) (f h : Val) (n : ℕ) (w : Word) :
    fill n (fun v => t.mix (f v) (h v)) w = t.mix (fill n f w) (fill n h w) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    simp only [fill_step,ih]
    rw [avg_mix]

theorem mean_mix (t : Pair) {a b c : Val} {n : ℕ} {K : ℝ}
    (h : ∀ w : Word, w.length = n → c w ≤ t.mix (a w) (b w))
    (ha : meanAt n a [] ≤ K) (hb : meanAt n b [] ≤ K) : meanAt n c [] ≤ K := by
  apply (meanAt_le (h := fun w => t.mix (a w) (b w)) h (Nat.zero_le _)).trans
  rw [meanAt,fill_mix]
  exact t.mix_le ha hb

def Ceiling (a : Val) (K : ℝ) := ∀ n : ℕ, meanAt n a [] ≤ K

theorem Ceiling.mono {a : Val} {K J : ℝ} (h : Ceiling a K) (hle : K ≤ J) :
    Ceiling a J := fun n => (h n).trans hle

theorem Ceiling.interpolate {a b : Costs} {r : Rates} {K : ℝ}
    (ha : Ceiling (a.expense r) K) (hb : Ceiling (b.expense r) K)
    (t : Pair) : Ceiling ((a.interpolate b t).expense r) K := fun n =>
  mean_mix t (fun w _ => a.interpolate_le b t r w) (ha n) (hb n)

theorem Ceiling.of_mass {r s : Rates} (hr : 0 < r.β)
    (hb : r.β = s.β) (hm : r.marked = s.marked) {G K : ℝ} (hg : 0 < G)
    (h : Ceiling (mass r G) K) : Ceiling ((Costs.standard r hg).expense s) K := by
  have he : (Costs.standard r hg).expense s = mass r G := by
    funext w
    rw [Costs.expense,← Costs.standard_mass hr hg w]
    congr 1
    apply Clock.ext_val
    · intro S; rfl
    intro S i _
    simp only [Costs.clock,balancedEvents,splitFactor,launch,land,endFactor,leg,load,rebate,mark,hb,hm]
  rwa [he]

def Certified (r : Rates) (G : ℝ) :=
  ∃ (f cost : Val) (w : ℕ) (lo hi : ℝ), Window (mass r G) f cost w lo hi

theorem certify_returns {r : Rates} (hr : 0 < r.β) {G : ℝ} (hg : 0 < G)
    {P : Policy} {k : ℕ} {lo hi : ℝ} (h : P.Valid (mass r G) k lo hi) : Certified r G :=
  ⟨_,_,_,_,_,h.window (mass_weight hr hg)⟩

theorem Certified.ceiling {r : Rates} {G : ℝ} (h : Certified r G)
    (hr : 0 < r.β) (hg : 0 < G) : ∃ K, Ceiling (mass r G) K := by
  obtain ⟨_,_,_,_,_,hw⟩ := h
  exact ⟨_,hw.all_lengths (mass_weight hr hg)⟩

end Mott.Walk
