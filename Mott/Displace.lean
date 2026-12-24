module

public import Mott.BathEnergy

/-! Displace one boson at every constrained site, isometrically on the admissible basis. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

open Walk Walk.Advance

variable {x i j : Site L} {O C A P : Finset (Site L)} {r g : ℝ}

open Bath

variable {m a : Fock L N} {v : Fock L N → ℝ} {e : Edge L}

def disp (A P : Finset (Site L)) (m : Fock L N) : Config L :=
  fun i => if i ∈ A ∪ P then occ m i - 1 else occ m i

def domain (N : ℕ) (A P : Finset (Site L)) :=
  (univ : Finset (Fock L N)).filter (admissible A P)

@[simp] theorem mem_domain : m ∈ domain N A P ↔ admissible A P m := by simp [domain]

theorem disp_add (h : admissible A P m) (i : Site L) :
    disp A P m i + (if i ∈ A ∪ P then 1 else 0) = occ m i := by
  unfold disp
  split
  · next hi =>
    apply Nat.sub_add_cancel
    rcases mem_union.mp hi with hh|hh
    · exact (h.1 i hh).ge
    exact h.2 i hh
  rfl

theorem disp_inj (h : admissible A P m) (ha : admissible A P a) :
    disp A P m = disp A P a ↔ m = a := by
  refine ⟨fun he => occ_inj ?_,by rintro rfl; rfl⟩
  funext i
  rw [← disp_add h,← disp_add ha,he]

theorem disp_total (h : admissible A P m) (hn : N = sites L) :
    ∑ i, disp A P m i = ((A ∪ P)ᶜ).card := by
  have hh := sum_congr (s₁ := univ) rfl (fun i _ => disp_add h i)
  rw [sum_add_distrib,occupation_sum] at hh
  have ht : (∑ i, if i ∈ A ∪ P then (1:ℕ) else 0) = (A ∪ P).card := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]; simp
  rw [ht] at hh
  rw [card_compl,card_site]
  unfold sites at hn; omega

def pack (A P : Finset (Site L)) (v : Fock L N → ℝ) :=
  ∑ m ∈ domain N A P, v m • ket (disp A P m)

theorem pack_nn (A P : Finset (Site L)) (hv : ∀ m, 0 ≤ v m) : 0 ≤ pack A P v :=
  sum_nonneg fun i _ => smul_nonneg (hv i) (ket_nn _)

theorem pack_at (v : Fock L N → ℝ) (h : admissible A P m) :
    pack A P v (disp A P m) = v m := by
  rw [pack,Finsupp.finsetSum_apply,sum_eq_single_of_mem m (mem_domain.mpr h)]
  · simp
  intro k hk hkm
  simp [(disp_inj (mem_domain.mp hk) h).not.mpr hkm]

theorem pack_apply (A P : Finset (Site L)) (v : Fock L N → ℝ) (H : Ops L) (z : Vec L) :
    ip (H (pack A P v)) z =
      ∑ m ∈ domain N A P, v m * ip (H (ket (disp A P m))) z := by
  simp only [pack,map_sum,map_smul,LinearMap.smul_apply,LinearMap.sum_apply,smul_eq_mul]

theorem pack_sq (A P : Finset (Site L)) (v : Fock L N → ℝ) :
    ip (pack A P v) (pack A P v) = ∑ m ∈ domain N A P, v m * v m := by
  have hh := pack_apply A P v 1 (pack A P v)
  simp only [one_apply_eq_self,ip_ket] at hh
  rw [hh]
  exact sum_congr rfl fun i hi => by rw [pack_at _ (mem_domain.mp hi)]

end Mott.Gas
