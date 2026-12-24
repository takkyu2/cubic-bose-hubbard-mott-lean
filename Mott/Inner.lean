module

public import Mott.Insertion

/-! The odd sector has a determinantal scalar product at equal numbers. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott.Rep

variable {L M n m : ℕ} {p g : ℝ}

theorem sum_supported {α : Type} [Fintype α] (q : α → Prop) [DecidablePred q]
    (f : α → ℝ) (h : ∀ i, ¬q i → f i = 0) :
    ∑ i : {i // q i}, f i.val = ∑ i, f i := by
  rw [← Fintype.sum_subtype_add_sum_subtype q f,
    sum_eq_zero (s := univ) (f := fun i : {i // ¬q i} => f i.val) (fun i _ => h i i.property),
    add_zero]

def waveDot (w v : Wave L M) := ∑ X, ∑ t, w X t * v X t

theorem alt_parity (u : Fock L n → ℝ) (v : Fock L m → ℝ) (X : Labels L M)
    (s : Mask M) (hs : parity s ≠ -1) : rot (alt u v) X s = 0 :=
  turn_ne (tensor_minus u v X) hs

theorem lift_dot (M : ℕ) (u a : Fock L n → ℝ) (v b : Fock L m → ℝ) :
    lift M u v ⬝ᵥ lift M a b = 2 * Fintype.card (Mask M) *
      (waveDot (M := M) (tensor u v) (tensor a b) - waveDot (M := M) (tensor u v) (tensor b a)) := by
  rw [dotProduct,Fintype.sum_prod_type,waveDot,waveDot,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun X _ => ?_
  simp only [lift,cut]
  rw [sum_supported (fun s : Mask M => parity s = -1)
    (fun s => rot (alt u v) X s * rot (alt a b) X s)
    (fun s hs => by rw [alt_parity _ _ _ _ hs,zero_mul])]
  simp only [rot,turn_dot,alt,Pi.sub_apply,sub_mul,sum_sub_distrib]
  rw [← compl_sum (fun t => tensor v u X t * (tensor a b X t - tensor b a X t))]
  simp only [tensor_compl,mul_sub,sum_sub_distrib]
  ring

theorem tensor_dot_at (u a : Fock L n → ℝ) (v b : Fock L m → ℝ)
    {t : Mask M} (h : t.card = n) (k : tᶜ.card = m) :
    ∑ X, tensor u v X t * tensor a b X t = (u ⬝ᵥ a) * (v ⬝ᵥ b) := by
  rw [← B_pair u a,← B_pair v b,dotProduct,dotProduct,sum_mul_sum]
  rw [← Fintype.sum_prod_type (fun X : Labels L n × Labels L m =>
    (B L n *ᵥ u) X.1 * (B L n *ᵥ a) X.1 * ((B L m *ᵥ v) X.2 * (B L m *ᵥ b) X.2)),
    ← Equiv.sum_comp (splitEquiv h k)]
  refine sum_congr rfl fun X _ => ?_
  rw [tensor_apply u v h k,tensor_apply a b h k]
  simp only [splitEquiv,Equiv.coe_fn_mk]
  ring

theorem tensor_dot (hM : M = n+m) (u a : Fock L n → ℝ) (v b : Fock L m → ℝ) :
    waveDot (M := M) (tensor u v) (tensor a b) = M.choose n * ((u ⬝ᵥ a) * (v ⬝ᵥ b)) := by
  rw [waveDot,sum_comm,← sum_supported (fun t : Mask M => t.card = n)]
  · have eq (t : {s : Mask M // s.card = n}) :
        ∑ X, tensor u v X t.val * tensor a b X t.val = (u ⬝ᵥ a) * (v ⬝ᵥ b) :=
      tensor_dot_at u a v b t.property (by rw [card_compl,Fintype.card_fin,t.property,hM]; omega)
    simp only [eq,sum_const,card_univ,Fintype.card_finset_len,Fintype.card_fin,nsmul_eq_mul]
  intro t ht
  simp [tensor,piece,ht]

def normFactor (M n : ℕ) : ℝ := 2 * Fintype.card (Mask M) * M.choose n

theorem lift_same_dot (hM : M = 2*n) (u a v b : Fock L n → ℝ) :
    lift M u v ⬝ᵥ lift M a b =
      normFactor M n * ((u ⬝ᵥ a) * (v ⬝ᵥ b) - (u ⬝ᵥ b) * (v ⬝ᵥ a)) := by
  have h : M = n+n := by omega
  rw [lift_dot,tensor_dot h,tensor_dot h,normFactor]
  ring

theorem lift_cross_dot (hM : M = n+m) (hn : n ≠ m) (u a : Fock L n → ℝ)
    (v b : Fock L m → ℝ) :
    lift M u v ⬝ᵥ lift M a b = normFactor M n * ((u ⬝ᵥ a) * (v ⬝ᵥ b)) := by
  have hz : waveDot (M := M) (tensor u v) (tensor b a) = 0 := by
    rw [waveDot]
    refine sum_eq_zero fun X _ => sum_eq_zero fun t _ => ?_
    by_cases h : t.card = n
    · simp [tensor,piece,h,hn]
    simp [tensor,piece,h]
  rw [lift_dot,tensor_dot hM,hz,sub_zero,normFactor]
  ring

end Mott.Rep
