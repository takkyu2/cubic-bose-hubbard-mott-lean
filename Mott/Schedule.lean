module

public import Mathlib

/-! The ordered-time sum as a finite recurrence on sets of completed events. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott.Kernel

variable {ι κ η : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq η]
  [Fintype ι] [Fintype κ] [Fintype η]

/-- A rate on each cut and a nonnegative multiplier on adding a labeled event.
The empty and full cuts represent the two unbounded constant tails. -/
structure Clock (ι : Type) [DecidableEq ι] [Fintype ι] where
  rate : Finset ι → ℝ
  edge : Finset ι → ι → ℝ
  empty : rate ∅ = 0
  full : rate univ = 0
  positive : ∀ S, S.Nonempty → S ≠ univ → 0 < rate S
  nonneg : ∀ S i, 0 ≤ edge S i

namespace Clock

variable (C : Clock ι)

def incoming (v : Finset ι → ℝ) (S : Finset ι) :=
  ∑ i ∈ S, C.edge (S.erase i) i * v (S.erase i)

def outgoing (v : Finset ι → ℝ) (S : Finset ι) :=
  ∑ i ∈ Sᶜ, C.edge S i * v (insert i S)

theorem rate_nn (S : Finset ι) : 0 ≤ C.rate S := by
  rcases S.eq_empty_or_nonempty with he|hs
  · rw [he,C.empty]
  by_cases hu : S = univ
  · rw [hu,C.full]
  exact (C.positive S hs hu).le

def reverse : Clock ι where
  rate S := C.rate Sᶜ
  edge S i := C.edge ((insert i S)ᶜ) i
  empty := by simp [C.full]
  full := by simp [C.empty]
  positive S hs hu := C.positive _
    (Finset.nonempty_iff_ne_empty.mpr (by simpa using hu)) (by simpa using hs.ne_empty)
  nonneg _ _ := C.nonneg _ _

def price (S : Finset ι) := if S = univ then 1 else C.rate S

theorem price_pos {S : Finset ι} (hs : S.Nonempty) : 0 < C.price S := by
  unfold price
  split
  · norm_num
  · exact C.positive _ hs ‹_›

def next (v : Finset ι → ℝ) (S : Finset ι) := C.incoming v S / C.price S

def stage : ℕ → Finset ι → ℝ :=
  Nat.rec (motive := fun _ => Finset ι → ℝ) (fun _ => 1) (fun _ v => C.next v)

def past (S : Finset ι) := C.stage S.card S
def future (S : Finset ι) := C.reverse.past Sᶜ
def value := C.past univ

@[simp] theorem past_empty : C.past ∅ = 1 := rfl

@[simp] theorem future_full : C.future univ = 1 := by simp [future]

theorem past_step {S : Finset ι} (hs : S.Nonempty) : C.past S = C.next C.past S := by
  let k := S.card - 1
  have hk : S.card = k+1 := (Nat.sub_add_cancel (card_pos.mpr hs)).symm
  conv_lhs => rw [past,hk]
  change C.next (C.stage k) S = _
  rw [next,next,incoming,incoming]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [past,card_erase_of_mem hi]

theorem past_nn (S : Finset ι) : 0 ≤ C.past S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|hs
    · simp [he]
    rw [C.past_step hs,next]
    exact div_nonneg (sum_nonneg fun i hi => mul_nonneg (C.nonneg _ _) (ih _ (erase_ssubset hi)))
      (C.price_pos hs).le

theorem future_nn (S : Finset ι) : 0 ≤ C.future S := C.reverse.past_nn _

theorem forward {S : Finset ι} (hs : S.Nonempty) :
    C.incoming C.past S = C.price S * C.past S := by
  rw [C.past_step hs,next,mul_div_cancel₀ _ (C.price_pos hs).ne']

theorem backward {S : Finset ι} (hu : S ≠ univ) :
    C.outgoing C.future S = C.reverse.price Sᶜ * C.future S := by
  rw [future,← C.reverse.forward (Finset.nonempty_iff_ne_empty.mpr (by simpa using hu)),incoming,outgoing]
  refine sum_congr rfl fun i hi => ?_
  have he : (Sᶜ).erase i = (insert i S)ᶜ := by ext a; simp
  simp only [future,reverse,insert_erase hi,compl_compl]
  rw [he]

end Clock

end Mott.Kernel
