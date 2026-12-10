import AmbientFamilyTransfer
import AmbientMeridianSign
import AmbientBallMarks

/-! Transfer a single indexed family using isomorphisms that carry the actual
tube meridian and the entire based section. The basepoints used to test
rigidity can vary with the row. All Laurent modules use a common basepoint. -/
noncomputable section
open Set Function Topology OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace EmbeddedSurfaces.Geometry.Rim.History.AmbientTransfer
open ProductChartTurn RimIncidence KnotChoice
variable {S : ClosedOriented 2} {X Z : ClosedOriented 4}
variable {o₁ : Orientation 1 (StandardSphere 1)} {o₃ : Orientation 3 (StandardSphere 3)}

theorem top_eq_bot (A : Embedded S X) (p : S.carrier) (n : A.NormalizedAt p)
    (rigidity : RigidAt A p) (locX : GlobalLocal 4 X.carrier) :
    topExtendable A.surfaceIn = ⊥ := by
  apply (topExtendable_eq_bot_iff _).mpr
  intro h hc
  let _ := ChartedSpace.locallyPathConnectedSpace (Euclid 2) S.carrier
  let _ : PathConnectedSpace S.carrier := PathConnectedSpace.of_locallyPathConnectedSpace
  let δ : Arrow p (h.2.val p) := .mk (PathConnectedSpace.somePath p (h.2.val p))
  obtain ⟨χ,mer,null⟩:=n
  have zero : (Boundary.sectionHom A.tube.boundary p).range ≤ commutator _ := by
    rintro _ ⟨z,rfl⟩
    rw [←Group.Abelianization.ker_of]
    exact null z
  obtain ⟨a,fm,fp⟩:=MeridianBoundary.normalized_pair (fun v=>(locX v).1)
    A.surfaceIn A.tube h hc p δ χ mer zero
  exact rigidity h.2 δ (Based.equivalence (ProductTube.exteriorAction h hc) a) fm
    (fun z=>DFunLike.congr_fun fp z)

/-- The module and the rigidity and separation tests can be transported
at their respective basepoints using marks on the same target surfaces. -/
theorem of_marked_families {g : ℕ} (genus : HasGenus S g) (K : Covered o₁ o₃)
    (r₁ : IsRoundOrientation o₁) (r₃ : IsRoundOrientation o₃)
    (B : ℕ→Embedded S Z) (C : ℕ→Embedded S X)
    (u : S.carrier) (q : ℕ→S.carrier)
    (nu : ∀ i,(B i).NormalizedAt u) (nq : ∀ i,(B i).NormalizedAt (q i))
    (rigidity : ∀ i,RigidAt (B i) (q i))
    (sep : ∀ i j,i≠j → Separated (B i) (q i) (B j) (q j))
    (alex : ∀ i,Nonempty (Alexander.Carrier (PhysicalLaurent.mark (B i) u (nu i))
      ≃ₗ[LaurentPolynomial ℤ] K.cover.AlexanderModule))
    (marks : ∀ (i : ℕ) (p : S.carrier),∃ e : Exterior (B i) p ≃* Exterior (C i) p,
      e (Boundary.meridian (B i).tube.boundary p)=Boundary.meridian (C i).tube.boundary p ∧
      ∀ z,e ((B i).push p z)=(C i).push p z)
    (chartS : ChartBasis 1 S.carrier) (locS : GlobalLocal 2 S.carrier)
    (chartX : ChartBasis 3 X.carrier) (locX : GlobalLocal 4 X.carrier) :
    FamilyConclusion g X K.knot := by
  classical
  choose e mer sec using marks
  have nu' (i : ℕ) : (C i).NormalizedAt u :=
    normalized (B i) (C i) u (e i u) (mer i u) (sec i u) (nu i)
  have nq' (i : ℕ) : (C i).NormalizedAt (q i) :=
    normalized (B i) (C i) (q i) (e i (q i)) (mer i (q i)) (sec i (q i)) (nq i)
  apply family_conclusion_of_turns (X:=X) (S:=S) X.orientation K r₁ r₃ genus C u nu'
  · intro i
    exact top_eq_bot (C i) (q i) (nq' i)
      (rigid (B i) (C i) (q i) (e i _) (mer i _) (sec i _) (rigidity i)) locX
  · intro i j ne
    exact inequivalent (B i) (C i) (q i) (e i _) (e j _) (mer i _) (mer j _)
      (nq' i) (nq' j) (sep i j ne)
  · intro i
    exact ⟨(moduleEquiv (B i) (C i) u (e i u) (mer i u) (nu i) (nu' i)).trans (alex i).some⟩
  · intro i
    exact turn_of_local_classes (C i) u X.orientation chartS locS chartX locX


/-- Insert every member of the given marked sphere family into the same
coordinate ball of the simply connected target. The ball embedding for
each row deletes the section point over `u`; it gives the required markings
both over `u` and over that row's rigidity basepoint. -/
theorem inserted_family {g : ℕ} {o : Orientation 4 (StandardSphere 4)}
    (genus : HasGenus S g) (K : Covered o₁ o₃)
    (r₁ : IsRoundOrientation o₁) (r₃ : IsRoundOrientation o₃)
    (B : ℕ→Embedded S (AmbientBallInsertion.Sphere o)) (u : S.carrier) (q : ℕ→S.carrier)
    (nu : ∀ i,(B i).NormalizedAt u) (nq : ∀ i,(B i).NormalizedAt (q i))
    (rigidity : ∀ i,RigidAt (B i) (q i))
    (sep : ∀ i j,i≠j → Separated (B i) (q i) (B j) (q j))
    (alex : ∀ i,Nonempty (Alexander.Carrier (PhysicalLaurent.mark (B i) u (nu i))
      ≃ₗ[LaurentPolynomial ℤ] K.cover.AlexanderModule))
    (X : ClosedOriented 4) [SimplyConnectedSpace X.carrier] (x : X.carrier)
    (chartS : ChartBasis 1 S.carrier) (locS : GlobalLocal 2 S.carrier)
    (chartX : ChartBasis 3 X.carrier) (locX : GlobalLocal 4 X.carrier) :
    FamilyConclusion g X K.knot :=
  of_marked_families genus K r₁ r₃ B (fun i=>AmbientBallInsertion.framed (B i) u X x)
    u q nu nq rigidity sep alex (fun i p=>AmbientBallMarks.marked (B i) u X x p)
    chartS locS chartX locX

end EmbeddedSurfaces.Geometry.Rim.History.AmbientTransfer
#print axioms EmbeddedSurfaces.Geometry.Rim.History.AmbientTransfer.top_eq_bot
#print axioms EmbeddedSurfaces.Geometry.Rim.History.AmbientTransfer.of_marked_families
#print axioms EmbeddedSurfaces.Geometry.Rim.History.AmbientTransfer.inserted_family
