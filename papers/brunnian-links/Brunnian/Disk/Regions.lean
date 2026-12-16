module

public import Brunnian.Disk.Deformation

/-!
# The sharp exterior in the enlarged coordinates
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative.Tube

open Set Function Topology Fibers Branched Partner

variable {ι : Type} {L : ι → Region} {u w : ι → V → V}
    {A E : Region} {R a : ℝ} {x : V}

def sharp (R : ℝ) := {z ∈ block | R ≤ fstSq z}
def aperture (R : ℝ) := {z ∈ block | R < fstSq z}
def innerFace (R : ℝ) := {z ∈ block | fstSq z = R}
def torus (R : ℝ) := {z ∈ block | fstSq z = R ∧ sndSq z = 1}

theorem compact_core : IsCompact core :=
  compact_block.inter_right ((isClosed_eq (continuous_apply 0) continuous_const).inter
    (isClosed_eq (continuous_apply 1) continuous_const))

theorem compact_face (R : ℝ) : IsCompact (innerFace R) :=
  compact_block.inter_right (isClosed_eq first_sm.continuous continuous_const)

theorem compact_torus (R : ℝ) : IsCompact (torus R) :=
  compact_block.inter_right ((isClosed_eq first_sm.continuous continuous_const).inter
    (isClosed_eq second_sm.continuous continuous_const))

theorem stretch_block (ha : 0 < a) (ht : a ≤ 1) (hx : x ∈ block) :
    stretch a 1 x ∈ block := by
  obtain ⟨_,p,q⟩ := block_iff.mp hx
  refine block_iff.mpr ⟨stretch_plane _ _ _,?_,?_⟩
  · rw [first_stretch]
    exact (mul_le_of_le_one_right (sq_nonneg _) p).trans (by nlinarith)
  · rwa [second_stretch,one_pow,one_mul]

theorem shrink_back (ha : 0 < a) (hx : x ∈ block) (he : fstSq x ≤ a^2) :
    stretch a⁻¹ 1 x ∈ block := by
  refine block_iff.mpr ⟨stretch_plane _ _ _,?_,?_⟩
  · rw [first_stretch,inv_pow,inv_mul_le_iff₀ (by positivity),mul_one]
    exact he
  · rw [second_stretch,one_pow,one_mul]
    exact (block_iff.mp hx).2.2

theorem normal_image (ha : 0 < a) (ht : a ≤ 1) :
    stretch a 1 '' normalOpen = {z ∈ block | fstSq z < a^2} := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨stretch_block ha ht hx.1,?_⟩
    rw [first_stretch]
    exact mul_lt_of_lt_one_right (by positivity) (normal_iff.mp hx).2
  · rintro ⟨hz,p⟩
    refine ⟨_,normal_iff.mpr ⟨shrink_back ha hz p.le,?_⟩,
      stretch_cancel hz.1 (mul_inv_cancel₀ ha.ne') (one_mul 1)⟩
    rwa [first_stretch,inv_pow,inv_mul_lt_iff₀ (by positivity),mul_one]

theorem corner_image (ha : 0 < a) (ht : a ≤ 1) :
    stretch a 1 '' corner = torus (a^2) := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨_,p,q⟩ := corner_iff.mp hx
    refine ⟨stretch_block ha ht hx.1,?_,?_⟩
    · rw [first_stretch,p,mul_one]
    · rw [second_stretch,one_pow,one_mul,q]
  · rintro ⟨hz,p,q⟩
    refine ⟨_,corner_iff.mpr ⟨shrink_back ha hz p.le,?_,?_⟩,
      stretch_cancel hz.1 (mul_inv_cancel₀ ha.ne') (one_mul 1)⟩
    · rw [first_stretch,p,inv_pow,inv_mul_cancel₀ (by positivity)]
    · rw [second_stretch,one_pow,one_mul,q]

theorem corners_eq (ha : 0 < a) (ht : a ≤ 1)
    (e : ∀ i, EqOn (w i ∘ stretch a 1) (u i) block) :
    corners u = locus w (torus (a^2)) := by
  apply iUnion_congr
  intro i
  rw [← image_congr ((e i).mono (show corner ⊆ block from fun _ h => h.1)),image_comp,
    corner_image ha ht]

variable (h : DiskTubes L u)
include h

theorem raw_eq (ha : 0 < a) (ht : a ≤ 1)
    (e : ∀ i, EqOn (u i ∘ stretch a 1) (w i) block) :
    raw w = installed u (sharp (a^2)) := by
  have q : sharp (a^2) = block \ {z ∈ block | fstSq z < a^2} := by
    ext z
    exact ⟨fun p => ⟨p.1,fun b => b.2.not_ge p.2⟩,
      fun p => ⟨p.1,le_of_not_gt fun b => p.2 ⟨p.1,b⟩⟩⟩
  rw [q,installed_compl h (A := {z ∈ block | fstSq z < a^2}) (fun _ g => g.1)]
  unfold raw
  congr 1
  apply iUnion_congr
  intro i
  rw [← image_congr ((e i).mono (show normalOpen ⊆ block from fun _ h => h.1)),image_comp,
    normal_image ha ht]

theorem punctured_eq : installed u (block \ core) = plus \ ⋃ i, L i := by
  rw [installed_compl h (A := core) (fun _ g => g.1)]
  unfold locus
  simp only [h.center]

theorem installed_delete (a : A ⊆ block) (b : E ⊆ block) :
    installed u (A \ E) = installed u A \ locus u E := by
  ext y
  by_cases q : y ∈ locus u block
  · obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp q
    rw [at_installed h (sdiff_subset.trans a) i hz,mem_sdiff,mem_sdiff,at_installed h a i hz]
    have e : u i z ∈ locus u E ↔ z ∈ E := by
      refine ⟨fun g => (at_installed h b i hz).mp (Or.inr g),?_⟩
      exact fun g => mem_iUnion.mpr ⟨i,z,g,rfl⟩
    rw [e]
  exact ⟨fun p => ⟨installed_mono _ sdiff_subset p,fun g =>
    q (iUnion_mono (fun _ => image_mono b) g)⟩,fun p => Or.inl ⟨installed_sub h a p.1,q⟩⟩

theorem compact_union [Finite ι] (b : E ⊆ block) (c : IsCompact E) :
    IsCompact (locus u E) := isCompact_iUnion fun i =>
  c.image_of_continuousOn ((h.emb i).smooth.continuousOn.mono b)

theorem punctured_inside [Finite ι] :
    int4 (installed u (block \ core)) = int4 plus \ ⋃ i, L i := by
  have e : locus u core = ⋃ i, L i := by simp only [locus,h.center]
  have b : IsClosed (⋃ i, L i) := e ▸ (compact_union h (E := core) (fun _ g => g.1) compact_core).isClosed
  rw [punctured_eq h]
  exact inside_inter_open 4 plus b.isOpen_compl

end Brunnian.Relative.Tube
