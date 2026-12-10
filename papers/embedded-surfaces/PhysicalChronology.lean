import PhysicalCutEntry
import PhysicalReverseInduction

/-! Construct the marked comparison at each successive geometric replacement.
The geometric input is local to each cut. No exterior isomorphism, recognition
criterion or conjugacy-reflection assertion is supplied at the terminal stage. -/
noncomputable section
open Function Set OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace EmbeddedSurfaces.Geometry.Rim.History
open SurgerySpan RecognizedTower
variable {S : ClosedOriented 2} {X : ClosedOriented 4} {I : Type}
  (labels : I → MarkedGroup.{0}) (knots : ∀ i,KnotDatum (labels i)) (q : S.carrier)

/-- Local cut and oriented knot identifications on the literally constructed
successive sites. Every new embedding is computed by performing the surgery. -/
def CutsAlong (B : Embedded S X) : List (Site S) → List (Entry I (Loops S.carrier q)) → Prop
  | [], [] => True
  | A::sites, e::entries => Nonempty (CutSite labels knots q B A e) ∧
      CutsAlong (B.next A) sites entries
  | [], _::_ | _::_, [] => False

private theorem advance {seed a : State (Loops S.carrier q)} {records : List (I × Loops S.carrier q)}
    (hist : RecognizedTower.History seed labels a records) (n : Normalized a)
    (B : Embedded S X) (nb : B.NormalizedAt q) (V : Exterior B q ≃* a.carrier)
    (hμ : V (Boundary.meridian B.tube.boundary q)=a.mark.meridian)
    (hρ : ∀ p,V (B.push q p)=a.pushOff p)
    (sites : List (Site S)) (l : List (Entry I (Loops S.carrier q)))
    (cuts : CutsAlong labels knots q B sites l) (first : ∀ e ∈ l.head?, Ready labels n e)
    (chain : l.IsChain (fun e f => Follows e.cut f.cut)) (distinct : (l.map Entry.label).Nodup)
    (fresh : ∀ e ∈ l,e.label ∉ records.map Prod.fst) :
    ∃ z : State (Loops S.carrier q), Nonempty (RecognizedTower.History seed labels z (records++l.map Entry.record)) ∧
      Normalized z ∧ ∃ J : Exterior (B.perform sites) q ≃* z.carrier,
        J (Boundary.meridian (B.perform sites).tube.boundary q)=z.mark.meridian ∧
        ∀ p,J ((B.perform sites).push q p)=z.pushOff p := by
  induction l generalizing a records B sites with
  | nil =>
    cases sites with
    | nil => exact ⟨a,by simpa using (Nonempty.intro hist),n,V,hμ,hρ⟩
    | cons A sites => exact False.elim cuts
  | cons e l ih =>
    cases sites with
    | nil => exact False.elim cuts
    | cons A sites =>
      obtain ⟨⟨site⟩,rest⟩ := cuts
      have ready := first e (by simp)
      let step := entrySurgery labels knots ready
      let extended := RecognizedTower.History.add hist e.label e.cut.curve (fresh e (by simp)) step
      obtain ⟨W,wμ,wρ⟩ := site.next_mark n ready nb V hμ hρ
      have following : ∀ f ∈ l.head?, Ready labels (nextNormal labels knots ready) f := by
        cases l with
        | nil => simp
        | cons f tail =>
          simpa only [List.head?_cons,Option.mem_some_iff,forall_eq'] using
            (nextReady labels knots ready (List.isChain_cons_cons.mp chain).1)
      obtain ⟨z,H,N,J,meridian,push⟩ := ih extended (nextNormal labels knots ready)
        (B.next A) (B.normalized_next A q nb) W wμ wρ sites rest following (List.IsChain.tail chain)
        (List.nodup_cons.mp distinct).2 (by
          intro f hf
          have different : f.label≠e.label := fun he =>
            (List.nodup_cons.mp distinct).1 (he ▸ List.mem_map_of_mem hf)
          simpa [different] using fresh f (List.mem_cons_of_mem _ hf))
      exact ⟨z,by simpa [Entry.record,List.append_assoc] using H,N,J,meridian,push⟩

variable (B : Embedded S X) (nb : B.NormalizedAt q) (faith : Injective (B.push q))
  (tf : IsMulTorsionFree (Exterior B q)) (sites : List (Site S)) (l : List (Entry I (Loops S.carrier q)))
  (cuts : CutsAlong labels knots q B sites l) (first : ∀ e ∈ l.head?, Ready labels (B.state_normalized q nb faith tf) e)
  (chain : l.IsChain (fun e f => Follows e.cut f.cut)) (distinct : (l.map Entry.label).Nodup)
include cuts first chain distinct in
theorem Embedded.recognized_history :
    ∃ z : State (Loops S.carrier q), Nonempty (RecognizedTower.History (B.state q nb) labels z (l.map Entry.record)) ∧
      Normalized z ∧ ∃ J : Exterior (B.perform sites) q ≃* z.carrier,
        J (Boundary.meridian (B.perform sites).tube.boundary q)=z.mark.meridian ∧
        ∀ p,J ((B.perform sites).push q p)=z.pushOff p := by
  simpa using advance labels knots q (RecognizedTower.History.start :
    RecognizedTower.History (B.state q nb) labels (B.state q nb) []) (B.state_normalized q nb faith tf)
    B nb (MulEquiv.refl _) rfl (fun _ => rfl) sites l cuts first chain distinct (by simp)

include cuts first chain distinct in
theorem Embedded.physical_recovery (sep : DistinctLabels labels)
    (absent : ∀ i, Absent (B.state q nb).toMarkedGroup (labels i)) :
    let Y := B.perform sites
    ∀ (f : Loops S.carrier q ≃* Loops S.carrier q) (g : Exterior Y q ≃* Exterior Y q),
      g (Boundary.meridian Y.tube.boundary q)=Boundary.meridian Y.tube.boundary q →
      (∀ p,g (Y.push q p)=Y.push q (f p)) → ∀ e∈l, ∃ u : Loops S.carrier q,
        f e.cut.curve=MulAut.conj u e.cut.curve ∨ f e.cut.curve=MulAut.conj u e.cut.curve⁻¹ := by
  obtain ⟨z,⟨H⟩,_,J,mer,push⟩ := B.recognized_history labels knots q nb faith tf sites l cuts first chain distinct
  intro Y f g gm gp
  let k := (J.symm.trans g).trans J
  have km : k z.mark.meridian=z.mark.meridian := by
    change J (g (J.symm z.mark.meridian))=_
    rw [←mer,J.symm_apply_apply,gm]
  have kp (p) : k (z.pushOff p)=z.pushOff (f p) := by
    change J (g (J.symm (z.pushOff p)))=_
    rw [←push,J.symm_apply_apply,gp,push]
  intro e he
  exact H.recover sep absent faith f k km kp (List.mem_map.mpr ⟨e,he,rfl⟩)

end EmbeddedSurfaces.Geometry.Rim.History
#print axioms EmbeddedSurfaces.Geometry.Rim.History.Embedded.recognized_history
#print axioms EmbeddedSurfaces.Geometry.Rim.History.Embedded.physical_recovery
