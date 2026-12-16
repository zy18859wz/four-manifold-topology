module

public import Brunnian.Germs.Track
public import Brunnian.Pairs.Motion

/-!
# Four coordinates of a cutting ball

The first plane is normal and the second is the marked disk.
An embedding in four coordinates can be used as a ball chart in the
fixed ambient model, after a uniform rescaling of its domain.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Germs
open Set Function Filter Topology KnotUnits
open scoped ContDiff

def read (x : V) : Space := ((x 0,x 1),(x 2,x 3))

def write (u : Space) : V := ![u.1.1,u.1.2,u.2.1,u.2.2,0,0,0,0,0,0]

@[simp] theorem read_write (u : Space) : read (write u) = u := rfl

theorem write_plane (u : Space) : write u ∈ plane 4 := by
  intro j hj
  fin_cases j <;> first | rfl | exact False.elim ((by decide : ¬ 4 ≤ 0) hj) | simp at hj

theorem write_read {x : V} (h : x ∈ plane 4) : write (read x) = x := by
  funext j
  fin_cases j <;> first | rfl | exact (h _ (by decide)).symm

@[fun_prop] theorem read_smooth : ContDiff ℝ ∞ read := by
  unfold read
  fun_prop

@[fun_prop] theorem write_smooth : ContDiff ℝ ∞ write := by
  apply contDiff_pi.mpr
  intro j
  fin_cases j <;> simp [write] <;> fun_prop

theorem small_disk : ∃ T : Set Space, IsOpen T ∧ (0 : Space) ∈ T ∧ MapsTo write T (disk 4) := by
  have p : Continuous (squareSum 0 4) := by
    simp only [funext Stereo.sq4]
    fun_prop
  refine ⟨{z | squareSum 0 4 (write z) < 1},
    isOpen_lt (p.comp write_smooth.continuous) continuous_const,?_,
    fun z hz => ⟨write_plane z,le_of_lt hz⟩⟩
  change squareSum 0 4 (write 0) < 1
  norm_num [Stereo.sq4,write]

def scaled (c : ℝ) (x : V) : Space := read (c • x)

@[fun_prop] theorem scaled_smooth (c : ℝ) : ContDiff ℝ ∞ (scaled c) :=
  read_smooth.comp (by fun_prop : ContDiff ℝ ∞ (fun x : V => c • x))

theorem scale_exists {W : Set Space} (h : W ∈ 𝓝 (0 : Space)) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ MapsTo (scaled c) (disk 4) W := by
  have hr : read ⁻¹' W ∈ 𝓝 (0 : V) := read_smooth.continuous.continuousAt.preimage_mem_nhds
    (show W ∈ 𝓝 (read 0) from h)
  obtain ⟨U,sub,op,zc⟩ := mem_nhds_iff.mp hr
  obtain ⟨c,hc,hl,i⟩ := PairMotion.radius (Relative.compact_disk _) op zc
  exact ⟨c,hc,hl,fun x hx => sub (i x hx).1⟩

theorem scaled_zero_iff {c : ℝ} (p : 0 < c) (x : V) :
    (scaled c x).1 = 0 ↔ x 0 = 0 ∧ x 1 = 0 := by
  simp [scaled,read,Prod.ext_iff,p.ne']

theorem scaled_left {c : ℝ} (p : 0 < c) (h : c ≤ 1) {x : V} (hx : x ∈ disk 4) :
    c⁻¹ • write (scaled c x) = x := by
  rw [scaled,write_read ((PairMotion.scale p h).maps hx).1]
  exact inv_smul_smul₀ p.ne' x

theorem scaled_emb {f g : Space → Space} {c : ℝ} {W : Set Space} (p : 0 < c) (h : c ≤ 1)
    (hf : SmoothOn f W) (i : LeftInvOn g f W) (s : SmoothOn g (f '' W))
    (z : MapsTo (scaled c) (disk 4) W) (w : MapsTo (write ∘ f) W (disk 4)) :
    IsEmb (write ∘ f ∘ scaled c) (disk 4) (disk 4) := by
  have a := hf.comp (.of_contDiff (scaled_smooth c)) z
  refine ⟨w.comp z,(SmoothOn.of_contDiff write_smooth).comp a (mapsTo_univ _ _),
    (fun x => c⁻¹ • write x) ∘ g ∘ read,?_,?_⟩
  · intro x hx
    simp only [comp_apply,read_write,i (z hx)]
    exact scaled_left p h hx
  · have cont : ContDiff ℝ ∞ (fun x => c⁻¹ • write x) := by fun_prop
    apply (SmoothOn.of_contDiff cont).comp _ (mapsTo_univ _ _)
    apply s.comp (.of_contDiff read_smooth)
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,z hx,rfl⟩

end Brunnian.Germs
