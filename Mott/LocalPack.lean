module

public import Mott.Displace

/-! Displaced on-site energy including the constant shift at fixed unit filling. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology Mott.Rep

namespace Mott.Gas

variable {L M N n : ℕ}

open Walk Walk.Advance

variable {x i j : Site L} {O C A P : Finset (Site L)} {r g : ℝ}

open Bath

variable {m a : Fock L N} {v : Fock L N → ℝ} {e : Edge L}

def atCost (O P : Finset (Site L)) (s : Config L) (i : Site L) :=
  pot (s i) - base O P i * s i

theorem local_ket (O P : Finset (Site L)) (s : Config L) :
    localSum O P (ket s) = (∑ i, atCost O P s i) • ket s := by
  simp only [localSum,onSite,num,LinearMap.sum_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    at_ket,smul_smul,atCost,sub_smul,sum_smul]

theorem site_cost (hd : Disjoint A P) (h : admissible A P m) (i : Site L) :
    atCost (A ∪ P)ᶜ P (disp A P m) i = pot (occ m i) +
      (if i ∈ P then (occ m i:ℝ) - 1 else 0) - Refined.u * disp A P m i := by
  by_cases hi : i ∈ A
  · simp [atCost,pot,h.1 i hi,disp,hi,disjoint_left.mp hd hi]
  by_cases hp : i ∈ P
  · simp [atCost,pot,disp,base,hp,Nat.cast_sub (h.2 i hp)]; ring
  simp [atCost,disp,base,hi,hp]

theorem total_cost (hg : 0 < g) (hd : Disjoint A P)
    (h : admissible A P m) (hn : N = sites L) :
    ∑ i, atCost (A ∪ P)ᶜ P (disp A P m) i =
      g⁻¹*Bath.diag g P m - Refined.u*((A ∪ P)ᶜ).card := by
  rw [Bath.diag,inv_mul_cancel_left₀ hg.ne',← disp_total h hn,Nat.cast_sum]
  simp only [site_cost hd h,sum_sub_distrib,sum_add_distrib,← mul_sum,
    ← sum_filter,filter_mem_eq_inter,univ_inter,pot,pairs,← sum_div]

theorem pack_site (hg : 0 < g) (hd : Disjoint A P) (hn : N = sites L) (v : Fock L N → ℝ) :
    ip (pack A P v) (localSum (A ∪ P)ᶜ P (pack A P v)) =
      ∑ m ∈ domain N A P, v m *
        ((g⁻¹ * Bath.diag g P m - Refined.u * ((A ∪ P)ᶜ).card)*v m) := by
  rw [ip_comm,pack_apply]
  refine sum_congr rfl fun m hm => ?_
  have he := mem_domain.mp hm
  rw [local_ket,total_cost hg hd he hn,map_smul,LinearMap.smul_apply,smul_eq_mul,
    ip_ket,pack_at _ he]

end Mott.Gas
