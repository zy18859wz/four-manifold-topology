import EmbeddedSurfaces.Geometry.SeedCutBallInterior
import EmbeddedSurfaces.Geometry.SeedHeightBall

/-! The actual compact cut of the polynomial solid and its disk marks,
carried to the standard closed three-ball. -/
noncomputable section
open Set Topology Function
namespace EmbeddedSurfaces.Geometry.Seed.CutBall
private def transportedHeight (g : ℕ) :=
  (verticalHeight g).comp (⟨(floorDisk g).symm,(floorDisk g).symm.continuous⟩ : C(HeightBall.Square,floor g))
private theorem positive {g : ℕ} (q : HeightBall.Square) (hq : ‖q.val‖<1) :
    0<transportedHeight g q :=
  verticalHeight_pos ((floorDisk g).symm q) (by simpa using hq)

def ball (g : ℕ) : model g ≃ₜ HeightBall.Cube :=
  ((verticalEquiv g).trans (HeightBall.changeBase (floorDisk g) (verticalHeight g))).trans
    (HeightBall.ball (transportedHeight g) (fun _ => Real.sqrt_nonneg _) positive)

/-- Mark on the standard ball, with the original closed-disk parameter. -/
def diskOnBall {g : ℕ} (i : Fin g) (b : Bool) : C(closedDisk,HeightBall.Cube) :=
  (⟨ball g,(ball g).continuous⟩ : C(model g,HeightBall.Cube)).comp (face i b)

theorem diskOnBall_boundary {g : ℕ} (i : Fin g) (b : Bool) (w : closedDisk) :
    ‖(diskOnBall i b w).val‖=1 :=
  HeightBall.ball_perimeter (transportedHeight g) (fun _ => Real.sqrt_nonneg _) positive
    (HeightBall.changeBase (floorDisk g) (verticalHeight g) (verticalEquiv g (face i b w)))
    (face_floor_boundary i b w)

theorem diskOnBall_embedding {g : ℕ} (i : Fin g) (b : Bool) :
    IsClosedEmbedding (diskOnBall i b) :=
  (ball g).isClosedEmbedding.comp (face_closedEmbedding i b)

theorem diskOnBall_disjoint {g : ℕ} {i j : Fin g} {b c : Bool} (h : (i,b)≠(j,c)) :
    Disjoint (range (diskOnBall i b)) (range (diskOnBall j c)) := by
  apply Set.disjoint_left.mpr; rintro _ ⟨w,rfl⟩ ⟨v,eqn⟩
  exact Set.disjoint_left.mp (disjoint_faces h) ⟨w,rfl⟩ ⟨v,(ball g).injective eqn⟩

def glue (g : ℕ) : C(HeightBall.Cube,body g) :=
  (collapse g).comp (⟨(ball g).symm,(ball g).symm.continuous⟩ : C(HeightBall.Cube,model g))

theorem glue_quotient (g : ℕ) : IsQuotientMap (glue g) :=
  (quotientMap g).comp (ball g).symm.isQuotientMap

theorem glue_disk {g : ℕ} (i : Fin g) (b : Bool) (w : closedDisk) :
    (glue g (diskOnBall i b w)).val=VerticalDisk.diskMap i w := by
  change (collapse g ((ball g).symm (ball g (face i b w)))).val=_
  rw [Homeomorph.symm_apply_apply,collapse_face]

theorem glue_eq_iff {g : ℕ} (p q : HeightBall.Cube) :
    glue g p=glue g q ↔ p=q ∨ ∃ (i : Fin g) (w : closedDisk) (b : Bool),
      p = diskOnBall i b w ∧ q = diskOnBall i (!b) w := by
  change collapse g ((ball g).symm p)=collapse g ((ball g).symm q) ↔ _
  rw [collapse_eq_iff]
  constructor
  · rintro (e | ⟨i,w,b,e,f⟩)
    · exact Or.inl ((ball g).symm.injective e)
    · exact Or.inr ⟨i,w,b,(ball g).symm_apply_eq.mp e,(ball g).symm_apply_eq.mp f⟩
  · rintro (rfl | ⟨i,w,b,rfl,rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨i,w,b,(ball g).symm_apply_apply _,(ball g).symm_apply_apply _⟩

end EmbeddedSurfaces.Geometry.Seed.CutBall
#print axioms EmbeddedSurfaces.Geometry.Seed.CutBall.ball
#print axioms EmbeddedSurfaces.Geometry.Seed.CutBall.diskOnBall_boundary
#print axioms EmbeddedSurfaces.Geometry.Seed.CutBall.diskOnBall_embedding
#print axioms EmbeddedSurfaces.Geometry.Seed.CutBall.diskOnBall_disjoint
#print axioms EmbeddedSurfaces.Geometry.Seed.CutBall.glue_quotient
#print axioms EmbeddedSurfaces.Geometry.Seed.CutBall.glue_eq_iff
