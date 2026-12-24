module

public import Mott.Program

/-! A full matched history is bounded by its chronological code at every pair of positive regulator values. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace Mott.Bath

variable {L N n : ℕ} {z : Bool}

open Walk Walk.Advance Switching

variable {V : Type} [Fintype V] [DecidableEq V]
  {D : Film V (Site L)} {h : ℕ → Site L → ℕ} {w : Wiring V} {p : V} {x : Route L n}

namespace Ribbon

variable (R : Ribbon D p w x)

variable {M : ℕ} (B : Bonds D p)

variable {g μ ε τ : ℝ} (b : Stable z L N g) (hε : 0 < ε) (hτ : 0 < τ)
  (Ω : Fock L N) (a : Costs)

def code (J : R.Program M) := List.ofFn (fun i => label B w (J.seq i))

theorem charge_bill (r : D.Runs h) (t : ℕ) {m : Fock L N} (hm : occ m = D.back p w t)
    (f : Covered z g μ a) (he : 0 < ε) (ht : 0 < τ) :
    source z g ε a x (R.cut t) m ≤ bill g μ ε τ N (h t) := by
  rw [bill,R.charge r _ hm]
  exact R.source_bound r t hm f he ht

include hτ in
theorem ticket_step (r : D.Runs h) (f : Covered z g μ a) (J : R.Program M)
    (i : Fin M) (s : Done n × Fock L N) (hz : R.synced i s) :
    let A := system b hε Ω a x
    let q := R.payment z a (J.seq i) / bill g μ ε τ N (h i)
    (0 ≤ q ∧ q ≤ A.rules.pay s (label B w (J.seq i))) ∧
      R.synced (i.val+1) (A.rules.move s (label B w (J.seq i))) := by
  obtain ⟨S,m⟩ := s
  obtain ⟨he,hm⟩ := hz
  change S = R.cut i at he
  subst S
  have hh := R.advance B b hε Ω a r (J.seq i) m (by rw [J.order]; exact hm)
  rw [J.order] at hh
  refine ⟨?_,hh.2⟩
  have hd : 0 < source z g ε a x (R.cut i) m := (system b hε Ω a x).den_pos _ _
  have hle := R.charge_bill a r _ hm f hε hτ
  have hp : 0 ≤ R.payment z a (J.seq i) := by
    rw [← hh.1]
    rw [Stream.System.raw]
    cases label B w (J.seq i) with
    | inl j =>
      rw [Sum.elim_inl]; split
      · exact le_rfl
      exact (system b hε Ω a x).clock.nonneg _ _
    | inr e => exact (system b hε Ω a x).amp_nn _ _ _
  refine ⟨div_nonneg hp (hd.le.trans hle),?_⟩
  change _ ≤ (system b hε Ω a x).raw _ _ _ / source z g ε a x (R.cut i) m
  rw [hh.1]
  exact div_le_div_of_nonneg_left hp hd hle

include hτ in
theorem ticket_last (r : D.Runs h) (f : Covered z g μ a) (J : R.Program M)
    (he : h M = occ Ω) (ho : ∀ c, occ Ω c = 1)
    (s : Done n × Fock L N) (hz : R.synced M s) :
    (bill g μ ε τ N (h M))⁻¹ ≤ (system b hε Ω a x).rules.finish s := by
  obtain ⟨S,m⟩ := s
  obtain ⟨hs,hm⟩ := hz
  change S = R.cut M at hs
  subst S
  have heq : m = Ω := by
    apply occ_injective
    funext c
    rw [show occ m = D.back p w M from hm,Film.back,r.stock_one R.good _ (by rw [he,ho]),ho]
  subst m
  have hle := R.charge_bill a r M hm f hε hτ
  change _ ≤ (system b hε Ω a x).final (R.cut M) Ω / _
  rw [Stream.System.final,ite_eq_left (And.intro (Program.final R J) (show Ω = (system b hε Ω a x).base from rfl)),one_div]
  exact inv_anti₀ ((system b hε Ω a x).den_pos (R.cut M) Ω) hle

include hτ in
theorem ticket_bound (r : D.Runs h) (f : Covered z g μ a) (J : R.Program M)
    (he : h M = occ Ω) (ho : ∀ c, occ Ω c = 1) :
    (∏ t ∈ range (M+1), (bill g μ ε τ N (h t))⁻¹) * (∏ e, D.combined z p w e) ≤
      (system b hε Ω a x).rules.score (R.code B J) (∅,Ω) := by
  rw [mul_comm,← R.all_paid J r a]
  refine lower_score _ (R.synced (N := N)) _ _ (fun t => bill g μ ε τ N (h t))
    (R.ticket_step B b hε hτ Ω a r f J) (R.ticket_last b hε hτ Ω a r f J he ho) ?_
  refine ⟨by ext; simp,?_⟩
  funext c
  exact (ho c).trans (r.stock_one R.good _ (r.start c)).symm

end Ribbon

end Mott.Bath
