import EmbeddedSurfaces.Geometry.SeedFaces
/-! The polynomial double as four ordinary triangles glued by explicit intervals
on their boundary. The gluing predicate uses only real linear inequalities. -/
noncomputable section
open Set Function Topology
namespace EmbeddedSurfaces.Geometry.Seed.Faces
variable {g : ℕ}

def closedHole (x : ℝ) : Prop := ∃ i : Fin g, |x-center i| ≤ 1
def openHole (x : ℝ) : Prop := ∃ i : Fin g, |x-center i| < 1

private theorem floor_zero (x : ℝ) : envelope g x = 0 ↔ ¬openHole (g := g) x := by
  have h := holes_iff g x 0
  simp only [abs_zero] at h
  have H (i : Fin g) : 0 ≤ hole i (x,0) ↔ 1 ≤ |x-center i| := by
    unfold hole
    dsimp only
    rw [← abs_one (α := ℝ),← sq_le_sq]
    simp only [abs_one,ne_eq,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,add_zero,one_pow]
    constructor <;> intro z <;> linarith
  simp_rw [H] at h
  constructor
  · intro e ⟨i,hi⟩
    exact (not_lt.mpr ((h.mpr e.le) i)) hi
  · intro H
    exact le_antisymm (h.mp (fun i => le_of_not_gt fun hi => H ⟨i,hi⟩)) (floor_nonneg g x)

private theorem floor_hole (x : ℝ) : (∃ i : Fin g, hole i (x,envelope g x)=0) ↔ closedHole (g := g) x := by
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨i,?_⟩
    change (x-center i)^2+(envelope g x)^2-1=0 at hi
    rw [←abs_one (α := ℝ),←sq_le_sq]; nlinarith [sq_nonneg (envelope g x)]
  · rintro ⟨i,hi⟩
    let y := Real.sqrt (1-(x-center i)^2)
    have hh : 0 ≤ 1-(x-center i)^2 := by
      rw [←abs_one (α := ℝ),←sq_le_sq] at hi; nlinarith
    have hi' : hole i (x,y)=0 := by
      change (x-center i)^2+(Real.sqrt _)^2-1=0
      rw [Real.sq_sqrt hh]; ring
    have H := ((spine_description g (x,y)).mpr (Or.inr ⟨i,hi'⟩)).2
    change |y|=envelope g x at H
    rw [abs_of_nonneg (Real.sqrt_nonneg _)] at H
    exact ⟨i,H ▸ hi'⟩

theorem profile_signed (a : Bool) (x y : ℝ) : profile g (x,signed a y) = profile g (x,y) := by
  simp [profile,outer,hole]

def magnitude (p : Rectangle g) := Real.sqrt (profile g (p.1.val,ordinate p))

private theorem sign_eq (a b : Bool) (v : ℝ) : signed a v = signed b v ↔ a=b ∨ v=0 := by
  cases a <;> cases b <;> simp [signed] <;> constructor <;> intro h <;> linarith

def tip (p : Rectangle g) : Prop := |p.1.val|=radius g
def yEdge (p : Rectangle g) : Prop := tip p ∨ (p.2=0 ∧ ¬openHole (g := g) p.1.val)
def zEdge (p : Rectangle g) : Prop := tip p ∨ p.2=1 ∨ (p.2=0 ∧ closedHole (g := g) p.1.val)

private theorem at_tip (p : Rectangle g) (h : tip p) : roof g p.1=0 := by
  change |p.1.val|=radius g at h
  have H := congrArg (fun z : ℝ => z^2) h
  rw [sq_abs] at H
  simp [roof,H]

theorem yEdge_iff (p : Rectangle g) : yEdge p ↔ ordinate p=0 := by
  have hz : ordinate (p.1,0) = envelope g p.1 := by simp [ordinate]
  have tt := ordinate_same p.1 p.2 0
  change ordinate (p.1,p.2) = ordinate (p.1,0) ↔ _ at tt
  constructor
  · rintro (tip | ⟨h,h'⟩)
    · exact le_antisymm ((ordinate_bounds p).2.trans_eq (at_tip p tip))
        ((floor_nonneg _ _).trans (ordinate_bounds p).1)
    · exact (tt.mpr (Or.inl h)).trans (hz.trans ((floor_zero _).mpr h'))
  · intro he
    have e := le_antisymm ((ordinate_bounds p).1.trans he.le) (floor_nonneg g p.1)
    rcases tt.mp (he.trans (hz.trans e).symm) with h|h
    · exact Or.inr ⟨h,(floor_zero _).mp e⟩
    · exact Or.inl h

private theorem outer_eq (p : Rectangle g) :
    outer g (p.1.val,ordinate p)=0 ↔ p.2=1 ∨ tip p := by
  have hR := roof_sq p.1
  have h := ordinate_same p.1 p.2 1
  have hz : ordinate (p.1,1) = roof g p.1 := by simp [ordinate]
  rw [hz] at h
  apply Iff.trans _ h
  change (radius g)^2-p.1.val^2-(ordinate p)^2=0 ↔ _
  have h₁ := (floor_nonneg _ _).trans (ordinate_bounds p).1
  have h₂ : 0 ≤ roof g p.1 := Real.sqrt_nonneg _
  constructor <;> intro z <;> nlinarith

private theorem hole_eq (p : Rectangle g) : (∃ i : Fin g, hole i (p.1.val,ordinate p)=0) ↔
    (p.2=0 ∨ tip p) ∧ closedHole (g := g) p.1.val := by
  have hz : ordinate (p.1,0) = envelope g p.1 := by simp [ordinate]
  have h := ordinate_same p.1 p.2 0
  rw [hz] at h
  constructor
  · intro H
    have hh := ((spine_description g (p.1.val,ordinate p)).mpr (Or.inr H)).2
    change |ordinate p|=envelope g p.1 at hh
    rw [abs_of_nonneg ((floor_nonneg _ _).trans (ordinate_bounds p).1)] at hh
    exact ⟨h.mp hh,(floor_hole _).mp (hh ▸ H)⟩
  · rintro ⟨ha,hb⟩
    have he := h.mpr ha
    change ordinate p=envelope g p.1 at he
    rw [he]
    exact (floor_hole _).mpr hb

theorem zEdge_iff (p : Rectangle g) : zEdge p ↔ magnitude p=0 := by
  have h : 0 ≤ profile g (p.1.val,ordinate p) := (profile_nonneg_iff _ _).mpr (floor_mem true p)
  rw [magnitude,Real.sqrt_eq_zero h,←seam_iff]
  unfold seam zEdge
  rw [outer_eq,hole_eq]
  tauto

abbrev Pieces (g : ℕ) := (Bool × Bool) × Rectangle g

/-- The endpoint triangles are pinched at the two tips. The y sign can
switch on the gaps of the bottom edge, the z sign on the roof and hole arcs.
At a hole endpoint both switches are allowed. -/
def glue (u v : Pieces g) : Prop :=
  u.2.1=v.2.1 ∧ (u.2.2=v.2.2 ∨ tip u.2) ∧ (u.1.1=v.1.1 ∨ yEdge u.2) ∧ (u.1.2=v.1.2 ∨ zEdge u.2)

def realization (g : ℕ) : C(Pieces g,surface g) where
  toFun u := face u.1.1 u.1.2 u.2
  continuous_toFun := continuous_prod_of_discrete_left.mpr fun a => (face a.1 a.2).continuous

theorem realization_surj : Surjective (realization g) := by
  intro q; obtain ⟨a,b,h⟩ := quadrants_cover q
  obtain ⟨p,hp⟩ := (Set.ext_iff.mp (range_face a b) q).mpr h
  exact ⟨((a,b),p),hp⟩

theorem realization_eq (u v : Pieces g) : realization g u=realization g v ↔ glue u v := by
  obtain ⟨⟨a,b⟩,x,s⟩ := u
  obtain ⟨⟨c,d⟩,y,t⟩ := v
  change face a b (x,s) = face c d (y,t) ↔ x=y ∧ (s=t ∨ tip (x,s)) ∧ _ ∧ _
  by_cases h : x=y
  · subst y
    simp only [true_and]
    have hz (a b : Bool) (p : Rectangle g) : (face a b p).val =
        (p.1.val,signed a (ordinate p),signed b (magnitude p)) := by
      change (_,_,signed b (Real.sqrt (profile g (_,signed a (ordinate p))))) = _
      rw [profile_signed]; rfl
    rw [Subtype.ext_iff,hz,hz,Prod.ext_iff,Prod.ext_iff]
    simp only [true_and]
    constructor
    · rintro ⟨hy,hz'⟩
      have he := congrArg abs hy
      simp only [abs_signed,abs_of_nonneg ((floor_nonneg _ _).trans (ordinate_bounds _).1)] at he
      have he' : magnitude (x,s)=magnitude (x,t) := by unfold magnitude; rw [he]
      rw [←he] at hy
      rw [←he'] at hz'
      exact ⟨(ordinate_same _ _ _).mp he,((sign_eq _ _ _).mp hy).imp_right (yEdge_iff _).mpr,
        ((sign_eq _ _ _).mp hz').imp_right (zEdge_iff _).mpr⟩
    · rintro ⟨hs,ha,hb⟩
      have he := (ordinate_same _ _ _).mpr hs
      have he' : magnitude (x,s)=magnitude (x,t) := by unfold magnitude; rw [he]
      exact ⟨((sign_eq _ _ _).mpr (ha.imp_right (yEdge_iff _).mp)).trans (congrArg (signed c) he),
        ((sign_eq _ _ _).mpr (hb.imp_right (zEdge_iff _).mp)).trans (congrArg (signed d) he')⟩
  · exact iff_of_false (fun H => h (Subtype.ext (congrArg (fun z : surface g => z.val.1) H))) (fun H => h H.1)

def gluingRelation (g : ℕ) : Setoid (Pieces g) where
  r := glue
  iseqv := ⟨fun x => (realization_eq x x).mp rfl,fun {x y} h => (realization_eq y x).mp ((realization_eq x y).mpr h).symm,
    fun {x y z} h k => (realization_eq x z).mp (((realization_eq x y).mpr h).trans ((realization_eq y z).mpr k))⟩

/-- The quotient is defined by the interval-based edge gluings, and carries
the quotient topology. The codomain is the polynomial smooth surface itself. -/
def gluedHomeomorph (g : ℕ) : Quotient (gluingRelation g) ≃ₜ surface g := by
  let f : Quotient (gluingRelation g) → surface g := Quotient.lift (realization g) (fun x y h => (realization_eq x y).mpr h)
  have hi : Injective f := by
    intro x y; induction x using Quotient.inductionOn with | _ x =>
      induction y using Quotient.inductionOn with | _ y =>
        exact fun h => Quotient.sound ((realization_eq x y).mp h)
  have hs : Surjective f := fun q => by obtain ⟨u,hu⟩ := realization_surj q; exact ⟨⟦u⟧,hu⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hi,hs⟩) ((realization g).continuous.quotient_lift _)

end EmbeddedSurfaces.Geometry.Seed.Faces
