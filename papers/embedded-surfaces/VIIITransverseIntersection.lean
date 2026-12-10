import ChainVIIEnlargedFaces

/-! Compare the minimum among finite intersection sets with the minimum
in topologically transverse position. The only comparison input is a
local-position theorem for two Jordan curves on the surface. -/
noncomputable section
open Set Function Topology
namespace EmbeddedSurfaces.Geometry.SurfaceIntersection
open Labels Seed.EnlargedFaces
variable {S : ClosedOriented 2}

def TransverseIn (S : ClosedOriented 2) (c d : CurveClass S) (n : ℕ) : Prop :=
  ∃ a b : CircleImage S, curveClass S a=c ∧ curveClass S b=d ∧ CrossingCharts a b ∧
    (a.val∩b.val).Finite ∧ (a.val∩b.val).ncard=n

def TransverseMin (S : ClosedOriented 2) (c d : CurveClass S) (n : ℕ) : Prop :=
  TransverseIn S c d n ∧ ∀ m,TransverseIn S c d m → n≤m

/-- A finite two-curve graph can be put in crossing charts without creating
additional intersections. Local smoothing of a four-valent planar star
retains one crossing for alternating ends and removes it for nested ends. -/
def ResolveFinite (S : ClosedOriented 2) : Prop :=
  ∀ a b : CircleImage S,(a.val∩b.val).Finite →
    ∃ m,TransverseIn S (curveClass S a) (curveClass S b) m ∧ m≤(a.val∩b.val).ncard

theorem transverse_meet {c d : CurveClass S} {n : ℕ} (t : TransverseIn S c d n) : MeetIn S c d n := by
  obtain ⟨a,b,ac,bc,_,finite,count⟩:=t
  exact ⟨a,b,ac,bc,finite,count⟩

theorem disjoint_iff (c d : CurveClass S) : MeetIn S c d 0 ↔ TransverseIn S c d 0 := by
  refine ⟨?_,transverse_meet⟩
  rintro ⟨a,b,ac,bc,fin,num⟩
  have dis : a.val∩b.val=∅ := (Set.ncard_eq_zero fin).mp num
  exact ⟨a,b,ac,bc,fun _ hx=>(dis ▸ hx).elim,fin,num⟩

private theorem resolve (move : ResolveFinite S) {c d : CurveClass S} {n : ℕ} (h : MeetIn S c d n) :
    ∃ m,TransverseIn S c d m ∧ m≤n := by
  obtain ⟨a,b,rfl,rfl,fin,rfl⟩:=h
  exact move a b fin

theorem minimum_iff (move : ResolveFinite S) (c d : CurveClass S) (n : ℕ) :
    MinimumIntersection S c d n ↔ TransverseMin S c d n := by
  constructor
  · rintro ⟨realizes,min⟩
    obtain ⟨m,trans,le⟩:=resolve move realizes
    obtain rfl : m=n := le_antisymm le (min _ (transverse_meet trans))
    exact ⟨trans,fun j h=>min _ (transverse_meet h)⟩
  · rintro ⟨realizes,min⟩
    refine ⟨transverse_meet realizes,?_⟩
    intro j hj
    obtain ⟨m,hm,le⟩:=resolve move hj
    exact (min _ hm).trans le

theorem meetOnce_iff (move : ResolveFinite S) (c d : CurveClass S) :
    MeetOnce S c d ↔ TransverseMin S c d 1 := by
  rw [←minimum_iff move]
  exact ⟨fun h=>⟨h.1,fun m hm=>Nat.pos_of_ne_zero (fun e=>h.2 (e ▸ hm))⟩,
    fun h=>⟨h.1,fun zero=>by have := h.2 0 zero; omega⟩⟩

/-- The standard unsigned twist formula for transverse geometric intersection,
restricted to nonnegative powers. Both orientations of one twist convention
satisfy it. No stabilizer or dual-orbit condition occurs. -/
structure DehnLaws (S : ClosedOriented 2) where
  twist : CurveClass S → MappingClass S
  fixes (a) : twist a • a=a
  natural (f : MappingClass S) (a) : twist (f • a)=f*twist a*f⁻¹
  power {a b : CurveClass S} {k : ℕ} : TransverseMin S a b k → ∀ n : ℕ,
    TransverseMin S b (twist a ^ n • b) (n*k^2)

def dehnAction (move : ResolveFinite S) (D : DehnLaws S) : TwistAction S :=
  TwistAction.ofIntersection D.twist D.fixes D.natural fun {a b} h n=>
    (minimum_iff move _ _ _).mpr (by simpa using D.power ((meetOnce_iff move a b).mp h) n)

end EmbeddedSurfaces.Geometry.SurfaceIntersection
#print axioms EmbeddedSurfaces.Geometry.SurfaceIntersection.disjoint_iff
#print axioms EmbeddedSurfaces.Geometry.SurfaceIntersection.minimum_iff
#print axioms EmbeddedSurfaces.Geometry.SurfaceIntersection.meetOnce_iff
#print axioms EmbeddedSurfaces.Geometry.SurfaceIntersection.dehnAction
