import EmbeddedSurfaces.Surface.LabelTwistWalk
import EmbeddedSurfaces.Surface.FillOrdered

/-! A finite twist generating set for a centerless mapping class group
gives an ordered sequence extending a prescribed chain on the surface. -/
noncomputable section
open Set Function
namespace EmbeddedSurfaces.Geometry.Labels
variable {S : ClosedOriented 2}
abbrev NonsepVertex (S : ClosedOriented 2) := {c : CurveClass S // Nonseparating S c}

def DualGraphConnected (S : ClosedOriented 2) : Prop :=
  ∀ a b : NonsepVertex S, Relation.ReflTransGen (fun x y : NonsepVertex S => MeetOnce S x.val y.val) a b

private theorem joinRoute {a b : NonsepVertex S}
    (h : Relation.ReflTransGen (fun x y : NonsepVertex S => MeetOnce S x.val y.val) a b) (w : List (NonsepVertex S))
    (walk : (b::w).IsChain (fun x y => MeetOnce S x.val y.val)) :
    ∃ t : List (NonsepVertex S), (a::t).IsChain (fun x y => MeetOnce S x.val y.val) ∧
      ∀ d∈b::w, d∈a::t := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨w,walk,fun _ h => h⟩
  | @head x y edge _ ih =>
    obtain ⟨t,ht,contains⟩ := ih
    exact ⟨y::t,List.isChain_cons_cons.mpr ⟨edge,ht⟩,fun d hd => List.mem_cons_of_mem _ (contains d hd)⟩

private theorem visit (connected : DualGraphConnected S) (targets : List (NonsepVertex S)) (a : NonsepVertex S) :
    ∃ t : List (NonsepVertex S), (a::t).IsChain (fun x y => MeetOnce S x.val y.val) ∧
      ∀ d∈targets, d∈a::t := by
  induction targets generalizing a with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons b rest ih =>
    obtain ⟨w,h,seen⟩:=ih b
    obtain ⟨t,walk,contains⟩:=joinRoute (connected a b) w h
    exact ⟨t,walk, fun d hd => contains _ (by rcases List.mem_cons.mp hd with rfl|hr; exact List.mem_cons_self; exact seen _ hr)⟩

namespace TwistAction
variable (T : TwistAction S)

/-- The ordinary finite generation statement uses the twists as elements
of the actual mapping class group. -/
def Generates (C : List (NonsepVertex S)) : Prop :=
  Subgroup.closure (T.twist '' {c | ∃ d∈C, (d : CurveClass S)=c})=⊤

theorem central_of_generators (C : List (NonsepVertex S)) (gen : T.Generates C)
    {f : MappingClass S} (keep : ∀ d∈C, f • (d : CurveClass S)=d.val) :
    f∈Subgroup.center (MappingClass S) := by
  apply Subgroup.mem_center_iff.mpr
  intro z
  have hz : z∈Subgroup.closure (T.twist '' {c | ∃ d∈C, (d : CurveClass S)=c}) := gen.symm ▸ Subgroup.mem_top z
  induction hz using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨_,⟨d,hd,rfl⟩,rfl⟩:=hx
    have adj := T.natural f d.val
    rw [keep d hd] at adj
    exact eq_mul_inv_iff_mul_eq.mp adj
  | one => simp
  | mul a b _ _ ha hb => exact (Commute.mul_left (show Commute a f from ha) hb).eq
  | inv a _ ha => exact (show Commute a f from ha).inv_left.eq

/-- The completed list retains every entry in the specified prefix, has
pairwise distinct actual isotopy classes, and has trivial pointwise
stabilizer. No hypothesis about any curve stabilizer occurs. -/
theorem extend_by_generators (connected : DualGraphConnected S)
    (C : List (NonsepVertex S)) (gen : T.Generates C) (centerless : Subgroup.center (MappingClass S)=⊥)
    (P : List (CurveClass S)) (c : NonsepVertex S)
    (nodup : (P++[c.val]).Nodup) (chain : (P++[c.val]).IsChain (MeetOnce S))
    (old : ∀ v∈P, Nonseparating S v) :
    ∃ t : List (CurveClass S), let D:=P++[c.val]++t
      D.Nodup ∧ D.IsChain (MeetOnce S) ∧ (∀ v∈D,Nonseparating S v) ∧ stabilizer S D=⊥ := by
  obtain ⟨w,hw,allVisited⟩:=visit connected C c
  let tail:=w.map Subtype.val
  have walk : (c.val::tail).IsChain (MeetOnce S) := List.isChain_map_of_isChain Subtype.val (fun _ _ h=>h) hw
  have ns : ∀ v∈tail, Nonseparating S v := by
    intro v hv; obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv; exact x.property
  obtain ⟨t,ht,ct,nt,bound⟩:=T.freshen P c.val tail nodup walk ns
  refine ⟨t,ht,chain.append_overlap (l₃:=t) (by simpa using ct) (by simp),?_,le_bot_iff.mp ?_⟩
  · intro v hv; rcases List.mem_append.mp hv with prior|htail
    · rcases List.mem_append.mp prior with hp|hc
      · exact old _ hp
      · exact (List.mem_singleton.mp hc) ▸ c.property
    · exact nt v htail
  · intro f hf
    rw [←centerless]
    apply T.central_of_generators C gen
    intro d hd
    have v := allVisited d hd
    have : d.val ∈ c.val::tail := List.mem_map_of_mem (f:=Subtype.val) v
    exact bound hf _ (by simpa [List.append_assoc] using List.mem_append_right P this)

end TwistAction
end EmbeddedSurfaces.Geometry.Labels

namespace EmbeddedSurfaces.Geometry.Seed.FillChain
open Labels
variable {g : ℕ} (o : Orientation 2 (surface g))
local notation "Σ₀" => orientedSurface g o

theorem ordered_rigid_of_twists (hg : 2≤g) (T : TwistAction Σ₀)
    (connected : DualGraphConnected Σ₀) (C : List (NonsepVertex Σ₀)) (gen : T.Generates C)
    (centerless : Subgroup.center (MappingClass Σ₀)=⊥) :
    ∃ t : List (CurveClass Σ₀), let D:=ordered o++t
      D.Nodup ∧ D.IsChain (MeetOnce Σ₀) ∧ (∀ v∈D, Nonseparating Σ₀ v) ∧ stabilizer Σ₀ D=⊥ := by
  obtain ⟨len,nodup,chain,ns,_⟩:=filling o hg
  have ne : ordered o≠[] := by intro e; rw [e] at len; simp at len; omega
  have split:=List.dropLast_append_getLast ne
  let c : NonsepVertex Σ₀:=⟨(ordered o).getLast ne,ns _ (List.getLast_mem ne)⟩
  let P:=(ordered o).dropLast
  have eqn : P++[c.val]=ordered o:=split
  obtain ⟨t,ht⟩:=T.extend_by_generators connected C gen centerless P c (eqn ▸ nodup) (eqn ▸ chain)
    (fun v hv => ns v (eqn ▸ List.mem_append_left _ hv))
  exact ⟨t,by simpa only [eqn] using ht⟩

end EmbeddedSurfaces.Geometry.Seed.FillChain
#print axioms EmbeddedSurfaces.Geometry.Labels.TwistAction.central_of_generators
#print axioms EmbeddedSurfaces.Geometry.Labels.TwistAction.extend_by_generators
#print axioms EmbeddedSurfaces.Geometry.Seed.FillChain.ordered_rigid_of_twists
