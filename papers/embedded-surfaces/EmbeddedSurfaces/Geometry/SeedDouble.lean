import EmbeddedSurfaces.Geometry.SeedAtlas

/-! Geometric doubling of the disk with the g interiors removed. Quotient
identifications are made exactly along its g+1 boundary circles. -/
noncomputable section
open Set Function Topology
namespace EmbeddedSurfaces.Geometry.Seed

/-- The boundary consists of the outside circle and all the holes. -/
def seam (g : ℕ) (p : Plane) : Prop := outer g p = 0 ∨ ∃ i : Fin g, hole i p = 0

theorem seam_iff (g : ℕ) (p : Plane) : seam g p ↔ profile g p = 0 := by
  simp [seam,profile,Finset.prod_eq_zero_iff]

abbrev Sheets (g : ℕ) := domain g ⊕ domain g
private def planarProjection {g : ℕ} : Sheets g → domain g := Sum.elim id id

def doubleRelation (g : ℕ) : Setoid (Sheets g) where
  r a b := planarProjection a = planarProjection b ∧
    (a.isLeft = b.isLeft ∨ seam g (planarProjection a).val)
  iseqv := ⟨fun _ => ⟨rfl,Or.inl rfl⟩,by
    rintro _ _ ⟨h,h'⟩; exact ⟨h.symm,h'.imp Eq.symm (fun x => h ▸ x)⟩,by
    rintro _ _ _ ⟨h,hh⟩ ⟨j,hj⟩; refine ⟨h.trans j,?_⟩
    rcases hh with a | a
    · exact hj.imp (a.trans ·) (fun x => h ▸ x)
    · exact Or.inr a⟩

abbrev PlanarDouble (g : ℕ) := Quotient (doubleRelation g)

private def face (g : ℕ) : Sheets g → surface g := Sum.elim
  (fun p => ⟨upper g p.val, surface_sheets g ▸ Or.inl ⟨p.val,p.property,rfl⟩⟩)
  (fun p => ⟨lower g p.val, surface_sheets g ▸ Or.inr ⟨p.val,p.property,rfl⟩⟩)

private theorem mixed_faces {g : ℕ} (p q : domain g) :
    upper g p.val = lower g q.val ↔ p = q ∧ seam g p.val := by
  constructor
  · intro h
    have hp : p = q := Subtype.ext (congrArg xy h)
    subst q
    have hz : Real.sqrt (profile g p.val) = - Real.sqrt (profile g p.val) :=
      congrArg (fun s : Space => s.2.2) h
    exact ⟨rfl,(seam_iff _ _).mpr (by
      have hn := Real.sq_sqrt ((profile_nonneg_iff _ _).mpr p.property)
      rw [show Real.sqrt (profile g p.val) = 0 by linarith] at hn; linarith)⟩
  · rintro ⟨rfl,hs⟩
    simp [upper,lower,(seam_iff _ _).mp hs]

private theorem face_eq_iff (g : ℕ) (a b : Sheets g) :
    face g a = face g b ↔ (doubleRelation g).r a b := by
  cases a with
  | inl p =>
    cases b with
    | inl q =>
      change _ ↔ p = q ∧ (true = true ∨ _)
      simp only [true_or,and_true]
      exact ⟨fun h => Subtype.ext (congrArg (fun w : surface g => xy w.val) h),by rintro rfl; rfl⟩
    | inr q =>
      change ((⟨upper g p.val,_⟩ : surface g) = ⟨lower g q.val,_⟩) ↔ p = q ∧ (true = false ∨ seam g p.val)
      rw [Subtype.ext_iff, Bool.true_eq_false, false_or]
      exact mixed_faces p q
  | inr p =>
    cases b with
    | inl q =>
      rw [eq_comm]
      change _ ↔ p = q ∧ (false = true ∨ _)
      simp only [Bool.false_eq_true, false_or]
      change ((⟨upper g q.val,_⟩ : surface g) = ⟨lower g p.val,_⟩) ↔ _
      rw [Subtype.ext_iff, mixed_faces]
      constructor <;> rintro ⟨rfl,h⟩ <;> exact ⟨rfl,h⟩
    | inr q =>
      change _ ↔ p = q ∧ (false = false ∨ _)
      simp only [true_or,and_true]
      exact ⟨fun h => Subtype.ext (congrArg (fun w : surface g => xy w.val) h),by rintro rfl; rfl⟩

private theorem face_surjective (g : ℕ) : Surjective (face g) := by
  rintro ⟨p,hp⟩
  rw [surface_sheets] at hp
  rcases hp with ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩
  · exact ⟨Sum.inl ⟨q,hq⟩,rfl⟩
  · exact ⟨Sum.inr ⟨q,hq⟩,rfl⟩

/-- Both topological spaces in this identification carry their ordinary
quotient and Euclidean-subspace topologies. -/
def planarDoubleHomeomorph (g : ℕ) : PlanarDouble g ≃ₜ surface g := by
  let F := Quotient.lift (face g) (fun a b h => (face_eq_iff g a b).2 h)
  have hi : Injective F := by
    rintro a b; induction a using Quotient.inductionOn with | _ a =>
      induction b using Quotient.inductionOn with | _ b =>
        intro h; exact Quotient.sound ((face_eq_iff g a b).1 h)
  have hs : Surjective F := fun q => by
    obtain ⟨a,ha⟩ := face_surjective g q
    exact ⟨Quotient.mk (doubleRelation g) a,ha⟩
  have hcon : Continuous (face g) := by
    have hp := (profile_smooth g).continuous
    apply continuous_sumElim.mpr
    constructor <;> apply Continuous.subtype_mk <;> (first | unfold upper point | unfold lower point) <;> fun_prop
  letI : CompactSpace (domain g) := isCompact_iff_compactSpace.mp (domain_compact g)
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hi,hs⟩) (hcon.quotient_lift _)

end EmbeddedSurfaces.Geometry.Seed
