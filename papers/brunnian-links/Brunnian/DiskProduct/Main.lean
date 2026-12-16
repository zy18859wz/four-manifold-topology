module

public import Brunnian.DiskProduct.Open

/-!
# Product proof of the fundamental group calculation for parallel disks

The product calculation supplies the positive half used in the relative
satellite argument. The boundary inclusion is also kept. Both maps are
the actual inclusions of smooth submanifolds, with arbitrary choices
of basepoints and of whiskers in the two target manifolds.
-/

@[expose] public section
noncomputable section
namespace Brunnian.DiskProduct
open Set Function Relative Classifying

theorem PiIso.induced {a b : ℕ} {X : Body a} {Y : Body b} (h : PiIso X.pts Y.pts)
    (j : Emb X Y) (hj : j.f = id) : Bijective j.π := by
  obtain ⟨s,t⟩ := h
  exact (Matched.induced (ContinuousMap.inclusion s) (fun _ => by rw [hj];rfl)
    j.induced).properties.2.1.mp (t X.base)

variable {ι : Type} [Finite ι] {L : ι → Region}

theorem standard_open_groups (p : ParallelDisks L) (c : StandardChart L) :
    PiIso (plus \ omitted c.t) (sphere 4 \ omitted c.t) ∧
    PiIso (equator \ omitted c.t) (plus \ omitted c.t) := by
  obtain ⟨a,_,b⟩ := parallel_open_groups p (c.double standard_disks)
  have k : (plus \ omitted c.t) ∩ equator = equator \ omitted c.t := by
    ext x
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1⟩⟩
  have n : plus \ ⋃ i, (c.double standard_disks).north '' L i = plus \ omitted c.t := by
    change plus \ ⋃ i, c.chart '' L i = _
    simp only [c.image,removed_front]
  rw [n,sphereComplement,c.doubled] at a
  rw [n,k] at b
  exact ⟨a,b⟩

/-- The positive half needed for choosing the axis, together with the
equatorial link complement. The two presentations of L identify the same
system in the product block and in the smooth hemisphere model. -/
theorem positive_and_equator (p : ParallelDisks L) (c : StandardChart L)
    {O : Four} (ho : O.pts = sphere 4 \ omitted c.t) :
    ∃ (B : Four) (E : Body 3) (j : Emb B O) (i : Emb E B),
      B.pts = plus \ omitted c.t ∧ E.pts = equator \ omitted c.t ∧ bd4 B.pts = E.pts ∧
      j.f = id ∧ i.f = id ∧ Bijective j.π ∧ Bijective i.π := by
  obtain ⟨B,E,hb,he,h⟩ := standard_tubed_models c.positive c.positive.local_front
  rw [removed_front] at hb
  rw [removed_edge] at he
  obtain ⟨a,b⟩ := standard_open_groups p c
  rw [← hb,← ho] at a
  rw [← hb,← he] at b
  let j := Emb.incl B O a.choose
  let i := Emb.incl E B b.choose
  exact ⟨B,E,j,i,hb,he,h,rfl,rfl,a.induced j rfl,b.induced i rfl⟩

end Brunnian.DiskProduct
