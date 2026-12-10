import EmbeddedSurfaces.Geometry.SeedPageCover
import EmbeddedSurfaces.Geometry.SeedPerimeterArcs

/-! An unconditional based van Kampen presentation for the actual polynomial
surface, indexed by the path components of its geometric page perimeter. -/
noncomputable section
open Set Topology Function OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.Seed.PageCover
open PageBoundary ProductMarking
abbrev Components (g : ℕ) := ZerothHomotopy (perimeter g)
private def repr {g : ℕ} (j : Components g) := (ZerothHomotopy.mk_surjective j).choose
private theorem label {g : ℕ} (j : Components g) : ZerothHomotopy.mk (repr j)=j :=
  (ZerothHomotopy.mk_surjective j).choose_spec
private theorem piece {g : ℕ} (x : perimeter g) (j : Components g) :
    x ∈ pathComponent (repr j) ↔ ZerothHomotopy.mk x=j := by
  constructor
  · intro h; exact (ZerothHomotopy.sound h.some).symm.trans (label j)
  · intro h; exact Quotient.exact ((label j).trans h.symm)

private theorem relative_open {g : ℕ} (hg : 0<g) (j : Components g) :
    ∃ V : Set (Page g), IsOpen V ∧ Subtype.val ⁻¹' V = pathComponent (repr j) := by
  letI := PerimeterArcs.locally_path_connected g hg
  exact isOpen_induced_iff.mp (IsOpen.pathComponent (repr j))

private def neighborhood {g : ℕ} (hg : 0<g) (j : Components g) := (relative_open hg j).choose
private theorem trace_eq {g : ℕ} (hg : 0<g) (j : Components g) :
    Subtype.val '' pathComponent (repr j)=perimeter g ∩ neighborhood hg j := by
  have h := (relative_open hg j).choose_spec.2
  rw [←h]
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩; exact ⟨u.property,hu⟩
  · rintro ⟨hx,hu⟩; exact ⟨⟨x,hx⟩,hu,rfl⟩

def southPoint (g : ℕ) : perimeter g := by
  let q : HeightBall.Square := ⟨(0,-1),by simp [Metric.mem_closedBall,Prod.norm_def]⟩
  refine ⟨south g,q,rfl,by simp [q,Prod.norm_def],?_⟩
  intro i b u he
  have eqn : (-1:ℝ)=1 := congrArg (fun v : HeightBall.Square => v.val.2) he
  norm_num at eqn

private def markedRepr {g : ℕ} (j : Components g) : perimeter g := by
  classical
  exact if j=ZerothHomotopy.mk (southPoint g) then southPoint g else repr j

private theorem markedLabel {g : ℕ} (j : Components g) : ZerothHomotopy.mk (markedRepr j)=j := by
  classical
  unfold markedRepr
  split_ifs with h
  · exact h.symm
  · exact label j

/-- Open ambient representatives of the actual perimeter components, with
the component of the chosen vertical as preferred edge. -/
def regions (g : ℕ) (hg : 0<g) : Regions g (Components g) where
  patch := neighborhood hg
  isOpen j := (relative_open hg j).choose_spec.1
  connected j := (trace_eq hg j) ▸ (isPathConnected_pathComponent.image continuous_subtype_val)
  point j := ⟨(markedRepr j).val,(trace_eq hg j) ▸ ⟨markedRepr j,(piece ..).mpr (markedLabel j),rfl⟩⟩
  covers x hx := by
    let p : perimeter g := ⟨x,hx⟩
    let j := ZerothHomotopy.mk p
    exact ⟨j,(show x∈perimeter g ∩ neighborhood hg j from
      (trace_eq hg j) ▸ ⟨p,(piece p j).mpr rfl,rfl⟩).2⟩
  disjoint h := by
    apply Set.disjoint_left.mpr
    intro x hi hj
    have hp : x ∈ perimeter g := hi.1
    let p : perimeter g := ⟨x,hp⟩
    have mem (k) (hk : x∈neighborhood hg k) : ZerothHomotopy.mk p=k := by
      apply (piece p k).mp
      rw [← (relative_open hg k).choose_spec.2]; exact hk
    exact h ((mem _ hi.2).symm.trans (mem _ hj.2))
  preferred := ZerothHomotopy.mk (southPoint g)

@[simp] theorem component_preferred_point (g : ℕ) (hg : 0<g) :
    ((regions g hg).point (regions g hg).preferred).val=south g := by
  simp [regions,markedRepr,southPoint]

/-- Concrete marked van Kampen cover, requiring only positive genus. -/
def actualCover (g : ℕ) (hg : 0<g) := cover (regions g hg)

/-- The physical surface group has two page vertex groups, one edge for each
component of the actual perimeter and a stable letter for each nonpreferred
edge. The same peripheral loop occurs on both sides. -/
theorem byPages (g : ℕ) (hg : 0<g) {G : Type*} [Group G]
    (f h : Loops (Page g) (south g) →* G) (letter : Components g → G)
    (preferred : letter (regions g hg).preferred=1)
    (edge : ∀ j x, f (peripheral (regions g hg) j x)=MulAut.conj (letter j) (h (peripheral (regions g hg) j x))) :
    let D := regions g hg
    let P := actualCover g hg
    ∃! Φ : Loops (surface g) ((surfaceEquiv g).symm P.basepoint) →* G,
      let F := Φ.comp (groupEquiv D).symm.toMonoidHom
      F.comp P.fromU=f.comp (vertex (g:=g) true).toMonoidHom ∧
      F.comp (P.fromV ())=h.comp (vertex (g:=g) false).toMonoidHom ∧
      ∀ j, F (P.stableLetter () j)=letter j := by
  apply presentation (regions g hg) _ _ letter preferred
  intro j x
  change f (vertex true _) = MulAut.conj (letter j) (h (vertex false _))
  rw [(attaching_maps (regions g hg) j x).1,(attaching_maps (regions g hg) j x).2]
  exact edge j x

end EmbeddedSurfaces.Geometry.Seed.PageCover
#print axioms EmbeddedSurfaces.Geometry.Seed.PageCover.actualCover

#print axioms EmbeddedSurfaces.Geometry.Seed.PageCover.byPages
