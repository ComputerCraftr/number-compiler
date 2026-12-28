theory Double_Reverse_Seed97_Interface
  imports Double_Reverse_Cut_Guards.Double_Reverse_Guard_Rules
begin

text \<open>The 23-cell aperture starts at one-based units-first even cut 400.
This interface states the obligations for connecting a finite checker to the
physical evolution. The transition, driver, and sink claims are assumptions;
the Python regression does not discharge them in the HOL kernel.\<close>

definition seed97_aperture :: "nat list \<Rightarrow> nat \<Rightarrow> nat list" where
  "seed97_aperture w t = take 23 (drop 399 (if even t then w else rev w))"

definition seed97_node :: "nat list \<Rightarrow> nat \<Rightarrow> (nat \<times> nat list)" where
  "seed97_node w b = (b mod 432, seed97_aperture w (4*b))"

lemma seed97_aperture_length:
  assumes "422 \<le> length w"
  shows "length (seed97_aperture w t) = 23"
  using assms by (simp add: seed97_aperture_def)

lemma seed97_aperture_read:
  assumes "400 \<le> length w"
  shows "hd (seed97_aperture w t) = rail_digit False 400 w t"
  using assms by (simp add: seed97_aperture_def rail_digit_def hd_drop_conv_nth)

lemma seed97_sink_future:
  fixes transition :: "(nat \<times> nat list) \<Rightarrow> (nat \<times> nat list) \<Rightarrow> bool"
  assumes entry: "seed97_node (physical 15) (origin+15) \<in> sink"
    and physical_step: "\<And>k. transition (seed97_node (physical k) (origin+k))
       (seed97_node (physical (Suc k)) (origin+Suc k))"
    and closed: "\<And>x y. x \<in> sink \<Longrightarrow> transition x y \<Longrightarrow> y \<in> sink"
  shows "seed97_node (physical (15+k)) (origin+15+k) \<in> sink"
proof (induction k)
  case 0
  show ?case using entry by simp
next
  case (Suc k)
  have step: "transition (seed97_node (physical (15+k)) (origin+(15+k)))
       (seed97_node (physical (Suc (15+k))) (origin+Suc (15+k)))"
    by (rule physical_step)
  show ?case using closed Suc.IH step by (simp only: add.assoc add_Suc_right)
qed

text \<open>The phase origin below is tick 28000. At tick 10644 its
four-tick phase is 413 modulo 432 and 125 modulo 144. These definitions
bind the interface to the actual physical seed and elapsed tick count.\<close>

definition seed97_row :: "nat \<Rightarrow> nat list" where
  "seed97_row k = (reflected_physical_word 2 ^^ (10644 + 4*k)) [7, 9]"

definition seed97_driver_phase :: "nat \<Rightarrow> nat" where
  "seed97_driver_phase k = (125+k) mod 144"

definition seed97_sink_phase :: "nat \<Rightarrow> nat" where
  "seed97_sink_phase k = (413+k) mod 432"

lemma seed97_physical_recurrence:
  "seed97_row (Suc k) = (reflected_physical_word 2 ^^ 4) (seed97_row k)"
proof -
  have tick: "10644 + 4*Suc k = 4 + (10644 + 4*k)" by arith
  show ?thesis unfolding seed97_row_def by (simp only: tick funpow_add comp_apply)
qed

lemma seed97_phase_alignment:
  "seed97_sink_phase k mod 144 = seed97_driver_phase k"
proof -
  have divisor: "(144::nat) dvd 432" by simp
  have shift: "413 + k = (125 + k) + 144 + 144" by arith
  show ?thesis unfolding seed97_sink_phase_def seed97_driver_phase_def
    by (simp only: mod_mod_cancel[OF divisor] shift mod_add_self2)
qed

definition seed97_sample :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "seed97_sample k j = rail_digit False 400 ((reflected_physical_word 2 ^^ j) (seed97_row k)) j"

lemma seed97_sample_physical:
  "seed97_sample k j = rail_digit False 400
    ((reflected_physical_word 2 ^^ (10644+4*k+j)) [7,9]) (10644+4*k+j)"
proof -
  have tick: "10644+4*k+j = j+(10644+4*k)" by (rule add.commute)
  show ?thesis unfolding seed97_sample_def seed97_row_def rail_digit_def
    by (simp only: tick funpow_add comp_apply, simp)
qed

theorem seed97_conditional_periodic_cut:
  fixes transition :: "(nat \<times> nat list) \<Rightarrow> (nat \<times> nat list) \<Rightarrow> bool"
    and phase_digit :: "nat \<Rightarrow> nat \<Rightarrow> nat"
    and emit :: "(nat \<times> nat list) \<Rightarrow> nat \<Rightarrow> nat"
  assumes entry: "seed97_node (seed97_row 15) (413+15) \<in> sink"
    and step: "\<And>k. transition (seed97_node (seed97_row k) (413+k))
       (seed97_node (seed97_row (Suc k)) (413+Suc k))"
    and closed: "\<And>x y. x \<in> sink \<Longrightarrow> transition x y \<Longrightarrow> y \<in> sink"
    and singleton: "\<And>phase aperture j. (phase, aperture) \<in> sink \<Longrightarrow> j < 4 \<Longrightarrow>
       emit (phase, aperture) j = phase_digit phase j"
    and bound: "\<And>k j. j < 4 \<Longrightarrow> 400 \<le> length ((reflected_physical_word 2 ^^ j) (seed97_row k)) \<Longrightarrow> seed97_sample k j =
      emit (seed97_node (seed97_row k) (413+k)) j"
    and wide: "\<And>k r. r < 4 \<Longrightarrow> 400 \<le> length ((reflected_physical_word 2 ^^ r) (seed97_row k))"
    and phase: "j < 4"
  shows "seed97_sample (15+k) j = phase_digit (seed97_sink_phase (15+k)) j"
    and "seed97_sample (15+k+432) j = seed97_sample (15+k) j"
proof -
  have read: "seed97_sample (15+n) j = phase_digit (seed97_sink_phase (15+n)) j" for n
  proof -
    have member: "seed97_node (seed97_row (15+n)) (413+15+n) \<in> sink"
      by (rule seed97_sink_future[where physical=seed97_row and origin=413 and transition=transition,
        OF entry step closed])
    note emitted = singleton[OF member[unfolded seed97_node_def] phase]
    show ?thesis using emitted by (simp only: bound[OF phase wide[OF phase]] seed97_node_def seed97_sink_phase_def add.assoc)
  qed
  show "seed97_sample (15+k) j = phase_digit (seed97_sink_phase (15+k)) j" by (rule read)
  have shift: "seed97_sink_phase (15+(k+432)) = seed97_sink_phase (15+k)"
    unfolding seed97_sink_phase_def by (simp only: add.assoc[symmetric] mod_add_self2)
  show "seed97_sample (15+k+432) j = seed97_sample (15+k) j"
    using read[of "k+432"] read[of k] shift by (simp only: add.assoc)
qed

text \<open>In an application, physical k must be the actual row at tick
10644 + 4*k. The step premise must establish the 144-block left driver, both
right inlet possibilities, edge separation, and physical trim semantics.
The entry and closed premises must be established for the checked 4703-state
sink, including the 15-block universal entry. No such certificate is imported
by this theory.\<close>

ML \<open>
  val checked = @{thms seed97_aperture_length seed97_aperture_read seed97_sink_future
    seed97_sample_physical seed97_physical_recurrence seed97_phase_alignment seed97_conditional_periodic_cut};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted seed 97 interface";
\<close>
end
