module

public import Brunnian.Bing.Whiskers

/-!
# Two-sided open sets attached to a simply connected region

Normalize the whiskers first on the central region, then on each
attached neighborhood. They agree along the negative side. The
comparison on the positive side gives a single group element for each
label. Every path lying in one member of the cover has its class
determined by the sides containing its endpoints.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bing
open Set Function

structure CutCover (X : Four) (ι : Type) where
  U : Set X.pts
  N : ι → Set X.pts
  P : ι → Set X.pts
  M : ι → Set X.pts
  openU : IsOpen U
  openN : ∀ i, IsOpen (N i)
  simpleU : IsSimplyConnected U
  simpleN : ∀ i, IsSimplyConnected (N i)
  positive : ∀ i, IsPathConnected (P i)
  negative : ∀ i, IsPathConnected (M i)
  apart : Pairwise fun i j => Disjoint (N i) (N j)
  sides : ∀ i, U ∩ N i = P i ∪ M i
  opposite : ∀ i, Disjoint (P i) (M i)
  cover : ∀ x, x ∈ U ∨ ∃ i, x ∈ N i

namespace CutCover
variable {X : Four} {ι : Type} (C : CutCover X ι)

theorem pos (i : ι) : C.P i ⊆ C.U ∩ C.N i := by rw [C.sides];exact subset_union_left

theorem neg (i : ι) : C.M i ⊆ C.U ∩ C.N i := by rw [C.sides];exact subset_union_right

open Classical in
def tag (g : ι → X.π) (i : ι) (x : X.pts) : X.π :=
  if x ∈ C.P i then g i else 1

structure Reads (δ : Basings X) (g : ι → X.π) : Prop where
  base : ∀ {x y : X.pts} (p : Path x y), range p ⊆ C.U → basedPath δ p = 1
  across : ∀ i {x y : X.pts} (p : Path x y), range p ⊆ C.N i →
    basedPath δ p = (C.tag g i y)⁻¹ * C.tag g i x

theorem match_on_sides (δ : Basings X) {u : X.pts → X.π} (hu : Potential δ C.U u)
    (i : ι) : ∃ (v : X.pts → X.π) (g : X.π), Potential δ (C.N i) v ∧
      (∀ x ∈ C.P i, v x * (u x)⁻¹ = g) ∧ ∀ x ∈ C.M i, v x * (u x)⁻¹ = 1 := by
  obtain ⟨v,hv⟩ := potential δ (C.simpleN i)
  obtain ⟨a,ha⟩ := (C.negative i).nonempty
  obtain ⟨b,hb⟩ := (C.positive i).nonempty
  let c := (v a * (u a)⁻¹)⁻¹
  refine ⟨fun x => c * v x,c * (v b * (u b)⁻¹),?_,?_,?_⟩
  · intro x y p h
    rw [hv p h,mul_inv_rev,mul_assoc,inv_mul_cancel_left]
  · intro x hx
    rw [mul_assoc,hu.transition hv (C.positive i) (C.pos i) hx hb]
  · intro x hx
    rw [mul_assoc,hu.transition hv (C.negative i) (C.neg i) hx ha]
    exact inv_mul_cancel _

theorem extend (u : X.pts → X.π) (v : ι → X.pts → X.π) :
    ∃ w : X.pts → X.π, EqOn w u C.U ∧ ∀ i, EqOn w (v i) (C.N i \ C.U) := by
  have h (x : X.pts) : ∃ a, (x ∈ C.U → a = u x) ∧ ∀ i, x ∈ C.N i \ C.U → a = v i x := by
    rcases C.cover x with hx|⟨i,hi⟩
    · exact ⟨u x,fun _ => rfl,fun _ h => False.elim (h.2 hx)⟩
    by_cases h : x ∈ C.U
    · exact ⟨u x,fun _ => rfl,fun _ h' => False.elim (h'.2 h)⟩
    refine ⟨v i x,fun hn => False.elim (h hn),fun j hj => ?_⟩
    have he : i = j := by
      by_contra e
      exact disjoint_left.mp (C.apart e) hi hj.1
    rw [he]
  choose w hw hk using h
  exact ⟨w,fun _ hx => hw _ hx,fun i _ hx => hk _ i hx⟩

theorem choose_basings : ∃ δ g, C.Reads δ g := by
  let δ := someBasings X
  obtain ⟨u,hu⟩ := potential δ C.simpleU
  choose v g hv hp hn using C.match_on_sides δ hu
  obtain ⟨w,hw,hk⟩ := C.extend u v
  have he (i : ι) {x : X.pts} (hx : x ∈ C.N i) : C.tag g i x = v i x * (w x)⁻¹ := by
    by_cases hu' : x ∈ C.U
    · rw [hw hu']
      rcases (C.sides i).le ⟨hu',hx⟩ with h|h
      · rw [hp i x h,tag,ite_eq_left h]
      · rw [hn i x h,tag,ite_eq_right (fun e => disjoint_left.mp (C.opposite i) e h)]
    · rw [hk i ⟨hx,hu'⟩,mul_inv_cancel,tag,ite_eq_right (fun e => hu' (C.pos i e).1)]
  refine ⟨changeBasings δ w,g,?_,?_⟩
  · intro x y p h
    rw [basedPath_change,hu p h,hw (path_source_in h),hw (path_target_in h),
      mul_inv_cancel_left,mul_inv_cancel]
  · intro i x y p h
    rw [basedPath_change,hv i p h,he i (path_target_in h),he i (path_source_in h),
      mul_inv_rev,inv_inv]
    simp only [mul_assoc]

end CutCover
end Brunnian.Bing
