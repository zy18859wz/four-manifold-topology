module

public import Brunnian.CoveringLink.Source
public import Brunnian.Links.Unlabeled

/-!
# Recovering the exponent from actual branched covers

The input data for the test are a branch component and the rest of the link.
We use the whole preimage as a subset of the supplied closed source. No
choice of lifts, basings, generating system or chart on the source enters
the spanning test.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function KnotUnits CoverGroups

variable {ι : Type}

def coveringSubset (L : ι → Region) (i : ι) (X : Region) (q : V → V) : Region :=
  ⋃ k : {k // k ≠ i}, X ∩ q ⁻¹' L k.val

theorem coveringSubset.subset (L : ι → Region) (i : ι) (X : Region) (q : V → V) :
    coveringSubset L i X q ⊆ X := iUnion_subset fun _ => inter_subset_left

/-- The covering degrees detected by smooth unlinking of the full preimage
of the nonbranch components, with any closed connected source. -/
def unlinkDegrees (D : LinkData ι) (i : ι) : Set ℕ :=
  {d | ∃ (N : Four) (v q : V → V), BranchedSource N (D.u i) v q d ∧
    SpannedSet N.pts (coveringSubset D.L i N.pts q)}

theorem CyclicBranched.asSource {u v q : V → V} {d : ℕ} (h : CyclicBranched u v q d) :
    ∃ N : Four, N.pts = sphere 4 ∧ BranchedSource N u v q d := by
  obtain ⟨N,hN,hc⟩ := sphere_body (n := 4) (by decide) (by decide)
  exact ⟨N,hN,hc,h.order,h.base,by rw [hN]; exact h.lift,
    by rw [hN]; exact h.smooth,h.formula,by rw [hN]; exact h.away⟩

variable {m d : ℕ} {p : Fin m → ℕ} {M N : Four} {K : Tubed M}
    {U D : LinkData (Fin m)} {i : Fin m} {q v : V → V}

namespace Satellite
variable (S : Satellite K (axisWord p) U D)
  (P : TheoremAInputs) (H : Branched.Inputs)
  (hm : 2 ≤ m) (hp : ∀ j, 0 < p j) (h : Hypothesis11 K)

include S P H hm hp h

/-- Every prescribed cover gives the same decision, including when its
total space is presented as an arbitrary closed manifold. -/
theorem covers_unlink_iff (a : BranchedSource N (D.u i) v q d) :
    SpannedSet N.pts (coveringSubset D.L i N.pts q) ↔ d ∣ p i := by
  have hd := a.order
  let _ : NeZero d := ⟨by omega⟩
  obtain ⟨f,_,B,hf,_,_,e,_,_,c⟩ := proposition_4_1_source P H S hm hp h.2.1 a
  have he : f '' coveringSubset D.L i N.pts q = ⋃ t, B.Λ.L t := by
    rw [coveringSubset,image_iUnion]
    simp_rw [e]
    ext x
    simp only [mem_iUnion]
    exact ⟨fun ⟨k,j,b⟩ => ⟨(j,k),b⟩,fun ⟨⟨j,k⟩,b⟩ => ⟨k,j,b⟩⟩
  rw [hf.spannedSet_iff (coveringSubset.subset _ _ _ _) he,c.spheres.spannedSet,
    ← unlinked_iff B.Λ.subset]
  exact c.smooth h

theorem unlink_degrees (i : Fin m) (d : ℕ) :
    d ∈ unlinkDegrees D i ↔ 2 ≤ d ∧ d ∣ p i := by
  constructor
  · rintro ⟨N,v,q,a,z⟩
    exact ⟨a.order,(S.covers_unlink_iff P H hm hp h a).mp z⟩
  · rintro ⟨hd,div⟩
    obtain ⟨v,q,b⟩ := S.cyclic_branch H.toModels P.recognition P.avoidance hm hp i hd
    obtain ⟨N,_,a⟩ := b.asSource
    exact ⟨N,v,q,a,(S.covers_unlink_iff P H hm hp h a).mpr div⟩

theorem largest_unlink_degree (i : Fin m) (hi : 2 ≤ p i) :
    IsGreatest (unlinkDegrees D i) (p i) := by
  refine ⟨(S.unlink_degrees P H hm hp h i _).mpr ⟨hi,dvd_refl _⟩,?_⟩
  intro d hd
  exact Nat.le_of_dvd (hp i) ((S.unlink_degrees P H hm hp h i d).mp hd).2

theorem no_unlink_degree (i : Fin m) :
    unlinkDegrees D i = ∅ ↔ p i = 1 := by
  constructor
  · intro e
    have pos := hp i
    by_contra he
    have hmem := (S.largest_unlink_degree P H hm hp h i (by omega)).1
    rw [e] at hmem
    exact hmem
  · intro he
    apply eq_empty_iff_forall_notMem.mpr
    intro d hd
    obtain ⟨a,b⟩ := (S.unlink_degrees P H hm hp h i d).mp hd
    have c := Nat.le_of_dvd (hp i) b
    omega

theorem recover_by_branching (i : Fin m) :
    IsGreatest (insert 1 (unlinkDegrees D i)) (p i) := by
  have pos := hp i
  by_cases e : p i = 1
  · rw [(S.no_unlink_degree P H hm hp h i).mpr e,e]
    simp
  have a := S.largest_unlink_degree P H hm hp h i (by omega)
  refine ⟨Or.inr a.1,?_⟩
  rintro d (rfl | hd)
  · exact pos
  exact a.2 hd

end Satellite
end Brunnian
