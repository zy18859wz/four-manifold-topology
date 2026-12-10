import OrdinarySphereHistory
import EmbeddedSurfaces.Geometry.SeedVerticalAnnuli

/-! Obtain the relative arc classification by two surface theorems.
The cut classification only marks its two boundary circles. The arc
theorem concerns distinct boundary components of the compact page. -/
noncomputable section
open Set Function Topology ContinuousMap
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
namespace EmbeddedSurfaces.Geometry.Rim.History.SpanningArc
open ArcMarked Seed Seed.PageBoundary Seed.ProductMarking AnnularCut BoundaryCircles

variable {X : Type} [TopologicalSpace X] (j : C(Annulus,X)) (emb : IsOpenEmbedding j) (d : ℝ)

include emb in
private theorem bank_mem (b : Bool) (z : Circle) :
    j (z,ArcMarkedBanks.height d b) ∈ Compact.body j d := by
  rintro ⟨p,hp,e⟩
  have eqn := congrArg Prod.snd (emb.injective e)
  have h := hp.2
  rw [eqn] at h
  cases b <;> simp only [ArcMarkedBanks.height,Bool.false_eq_true,ite_false,ite_true] at h
  · linarith [h.1]
  · exact h.2.false

def bankPoint (b : Bool) : Compact.body j d := ⟨_,bank_mem j emb d b 1⟩
def boundaryLap (b : Bool) : Path (bankPoint j emb d b) (bankPoint j emb d b) :=
  Cutoff.turn.map ((j.continuous.comp (continuous_id.prodMk
    (continuous_const (y:=ArcMarkedBanks.height d b)))).subtype_mk (bank_mem j emb d b))

private theorem lap_on_bank (hd : 0<d) (b : Bool) (t : I) :
    ((boundaryLap j emb d b) t).val ∈ removed j (d+1) := by
  refine ⟨(Cutoff.turn t, ArcMarkedBanks.height d b),⟨mem_univ _,?_⟩,rfl⟩
  change -(d+1) ≤ ArcMarkedBanks.height d b ∧ ArcMarkedBanks.height d b ≤ d+1
  cases b <;> simp only [ArcMarkedBanks.height,Bool.false_eq_true,ite_false,ite_true] <;> constructor <;> linarith

/-- The ordinary compact cut, with the two bank turns and the boundary marked.
This quantifies over full annular coordinates, independently of rim surgery. -/
def BoundaryClassification (S : ClosedOriented 2) : Prop :=
  ∀ (j : C(Annulus,S.carrier)) (emb : IsOpenEmbedding j) (d : ℝ), 0<d →
    IsPathConnected (range (core j))ᶜ →
    ∃ (r : ℕ) (e : Compact.body j d ≃ₜ Page (2*r+1)),
      SameTraversal ((boundaryLap j emb d false).map e.continuous) (OddBoundaryWord.lap r) ∧
      SameTraversal ((boundaryLap j emb d true).map e.continuous) (mainLap r) ∧
      ∀ x, e x ∈ perimeter (2*r+1) ↔ x.val ∈ removed j (d+1)

def point (r : ℕ) (x : CircuitIndex.Color (2*r+1) × Clock) : Page (2*r+1) :=
  (VerticalAnnuli.boundary _ (by omega) x).val

def Proper {r : ℕ} {x y : Page (2*r+1)} (a : Path x y) : Prop :=
  ∀ t : I, 0<(t:ℝ) → (t:ℝ)<1 → a t ∉ perimeter (2*r+1)

/-- A boundary-fixing homeomorphism takes one proper embedded spanning
arc onto another with the same endpoints. The two circle coordinates must
have different component indices. -/
def Transitivity : Prop :=
  ∀ (r : ℕ) (x y : CircuitIndex.Color (2*r+1) × Clock), x.1≠y.1 →
    ∀ a b : Path (point r x) (point r y), IsEmbedding a → IsEmbedding b → Proper a → Proper b →
    ∃ h : Page (2*r+1) ≃ₜ Page (2*r+1), EqOn h id (perimeter (2*r+1)) ∧ h '' range a = range b

private theorem first {Y : Type} [TopologicalSpace Y] {a b x y : Y}
    {p : Path a b} {q : Path x y} (m : SameTraversal p q) : a=x := by
  obtain ⟨u,z,_,h⟩ := m
  exact p.source.symm.trans ((h 0).trans ((congrArg q z).trans q.source))

private theorem fixed_lap {Y : Type} [TopologicalSpace Y] {V : Set Y} {x y w v : Y}
    (p : Path x y) (q : Path w v) (e : Y ≃ₜ Y) (fix : EqOn e id V) (hp : ∀ t,p t∈V)
    (m : SameTraversal p q) : SameTraversal (p.map e.continuous) q := by
  obtain ⟨u,u₀,u₁,ht⟩ := m
  exact ⟨u,u₀,u₁,fun t=>(fix (hp t)).trans (ht t)⟩

attribute [local irreducible] ProductMarking.actual PageBoundary.south OddAccess.q₂ OddAccess.beta
  OddBoundaryWord.lap mainLap

/-- The simultaneous v2 placement follows by first classifying the banks,
then moving only the interior of the actual compact page. -/
theorem relative {S : ClosedOriented 2} (classify : BoundaryClassification S)
    (trans : Transitivity) : CompactArcClassification S := by
  intro A conn a embedded proper
  obtain ⟨r,e,neg,pos,perim⟩ := classify A.cylinder A.cylinder_open A.cutoff.d A.cutoff.hd conn
  let g := 2*r+1
  let x : CircuitIndex.Color g × Clock := (VerticalAnnuli.second r,((1/2:ℝ):Clock))
  let y : CircuitIndex.Color g × Clock := (0,0)
  have separate : x.1≠y.1 := by intro eqn; have n := congrArg Fin.val eqn; change 1=0 at n; omega
  have pext {u v : Page g} (h : ((actual g).symm (u,0)).val = ((actual g).symm (v,0)).val) : u=v :=
    congrArg Prod.fst ((actual g).symm.injective (Subtype.ext h))
  have hx : point r x=(OddAccess.q₂ r).val := pext (VerticalAnnuli.second_fiber r 0)
  have hy : point r y=south g := pext (VerticalAnnuli.first_fiber g (by omega) 0)
  have n₀ : e (bank A false)=(OddAccess.q₂ r).val := first neg
  have n₁ : e (bank A true)=south g := first pos
  let α : Path (point r x) (point r y) := (a.map e.continuous).cast (hx.trans n₀.symm) (hy.trans n₁.symm)
  let β : Path (point r x) (point r y) := (OddAccess.beta r).symm.cast hx hy
  have ea : IsEmbedding α := e.isEmbedding.comp embedded
  let : T2Space (Page (2*r+1)) := e.symm.isEmbedding.t2Space
  have eb : IsEmbedding β :=
    (((OddAccess.beta r).continuous.isClosedEmbedding (OddAccess.injective r)).isEmbedding).comp unitInterval.symmHomeomorph.isEmbedding
  have pa : Proper α := fun t t₀ t₁ h => proper t t₀ t₁ ((perim (a t)).mp h)
  have pb : Proper β := by
    intro t t₀ t₁
    apply OddAccess.interior_avoids r (unitInterval.symm t)
    change 0<1-(t:ℝ) ∧ 1-(t:ℝ)<1
    constructor <;> linarith
  obtain ⟨h,fix,im⟩ := trans r x y separate α β ea eb pa pb
  refine ⟨r,⟨⟨e.trans h,?_,?_,?_⟩⟩⟩
  · exact fixed_lap _ _ h fix (fun t=>(perim _).mpr (lap_on_bank _ _ _ A.cutoff.hd false t)) neg
  · exact fixed_lap _ _ h fix (fun t=>(perim _).mpr (lap_on_bank _ _ _ A.cutoff.hd true t)) pos
  · rintro _ ⟨t,rfl⟩
    have mem : h (α t) ∈ range β := im ▸ mem_image_of_mem h (mem_range_self t)
    obtain ⟨u,hu⟩ := mem
    exact ⟨unitInterval.symm u,hu⟩

end EmbeddedSurfaces.Geometry.Rim.History.SpanningArc
#print axioms EmbeddedSurfaces.Geometry.Rim.History.SpanningArc.relative
