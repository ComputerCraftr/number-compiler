theory Double_Reverse_Seed196_Aperture
  imports Double_Reverse_Seed196_Nested_Period.Double_Reverse_Seed196_Nested_Period
begin

text \<open>The 18-cell aperture starts at one-based units-first even cut 152.
This interface states the obligations for connecting a finite checker to the
physical evolution. The transition, driver, and sink claims are assumptions;
the Python regression does not discharge them in the HOL kernel.\<close>

definition seed196_152_aperture :: "nat list \<Rightarrow> nat \<Rightarrow> nat list" where
  "seed196_152_aperture w t = take 18 (drop 151 (if even t then rev w else w))"

definition seed196_152_node :: "nat list \<Rightarrow> nat \<Rightarrow> (nat \<times> nat list)" where
  "seed196_152_node w b = (b mod 192, seed196_152_aperture w (4*b))"

lemma seed196_152_aperture_length:
  assumes "169 \<le> length w"
  shows "length (seed196_152_aperture w t) = 18"
  using assms by (simp add: seed196_152_aperture_def)

lemma seed196_152_aperture_read:
  assumes "152 \<le> length w"
  shows "hd (seed196_152_aperture w t) = rail_digit True 152 w t"
  using assms by (simp add: seed196_152_aperture_def rail_digit_def hd_drop_conv_nth)

lemma seed196_152_sink_future:
  fixes transition :: "(nat \<times> nat list) \<Rightarrow> (nat \<times> nat list) \<Rightarrow> bool"
  assumes entry: "seed196_152_node (physical 265) (origin+265) \<in> sink"
    and physical_step: "\<And>k. transition (seed196_152_node (physical k) (origin+k))
       (seed196_152_node (physical (Suc k)) (origin+Suc k))"
    and closed: "\<And>x y. x \<in> sink \<Longrightarrow> transition x y \<Longrightarrow> y \<in> sink"
  shows "seed196_152_node (physical (265+k)) (origin+265+k) \<in> sink"
proof (induction k)
  case 0
  show ?case using entry by simp
next
  case (Suc k)
  have step: "transition (seed196_152_node (physical (265+k)) (origin+(265+k)))
       (seed196_152_node (physical (Suc (265+k))) (origin+Suc (265+k)))"
    by (rule physical_step)
  show ?case using closed Suc.IH step by (simp only: add.assoc add_Suc_right)
qed

definition seed196_152_row :: "nat \<Rightarrow> nat list" where
  "seed196_152_row k = (reflected_physical_word 2 ^^ (3016 + 4*k)) [6, 9, 1]"

definition seed196_152_driver_phase :: "nat \<Rightarrow> nat" where
  "seed196_152_driver_phase k = (0+k) mod 96"

definition seed196_152_sink_phase :: "nat \<Rightarrow> nat" where
  "seed196_152_sink_phase k = (0+k) mod 192"

lemma seed196_152_physical_recurrence:
  "seed196_152_row (Suc k) = (reflected_physical_word 2 ^^ 4) (seed196_152_row k)"
proof -
  have tick: "3016 + 4*Suc k = 4 + (3016 + 4*k)" by arith
  show ?thesis unfolding seed196_152_row_def by (simp only: tick funpow_add comp_apply)
qed

definition seed196_152_sample :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "seed196_152_sample k j = rail_digit True 152 ((reflected_physical_word 2 ^^ j) (seed196_152_row k)) j"

lemma seed196_152_sample_physical:
  "seed196_152_sample k j = rail_digit True 152
    ((reflected_physical_word 2 ^^ (3016+4*k+j)) [6,9,1]) (3016+4*k+j)"
proof -
  have tick: "3016+4*k+j = j+(3016+4*k)" by (rule add.commute)
  show ?thesis unfolding seed196_152_sample_def seed196_152_row_def rail_digit_def
    by (simp only: tick funpow_add comp_apply, simp)
qed

theorem seed196_152_conditional_periodic_cut:
  fixes transition :: "(nat \<times> nat list) \<Rightarrow> (nat \<times> nat list) \<Rightarrow> bool"
    and phase_digit :: "nat \<Rightarrow> nat \<Rightarrow> nat"
    and emit :: "(nat \<times> nat list) \<Rightarrow> nat \<Rightarrow> nat"
  assumes entry: "seed196_152_node (seed196_152_row 265) (0+265) \<in> sink"
    and step: "\<And>k. transition (seed196_152_node (seed196_152_row k) (0+k))
       (seed196_152_node (seed196_152_row (Suc k)) (0+Suc k))"
    and closed: "\<And>x y. x \<in> sink \<Longrightarrow> transition x y \<Longrightarrow> y \<in> sink"
    and singleton: "\<And>phase aperture j. (phase, aperture) \<in> sink \<Longrightarrow> j < 4 \<Longrightarrow>
       emit (phase, aperture) j = phase_digit phase j"
    and bound: "\<And>k j. j < 4 \<Longrightarrow> 152 \<le> length ((reflected_physical_word 2 ^^ j) (seed196_152_row k)) \<Longrightarrow> seed196_152_sample k j =
      emit (seed196_152_node (seed196_152_row k) (0+k)) j"
    and wide: "\<And>k r. r < 4 \<Longrightarrow> 152 \<le> length ((reflected_physical_word 2 ^^ r) (seed196_152_row k))"
    and phase: "j < 4"
  shows "seed196_152_sample (265+k) j = phase_digit (seed196_152_sink_phase (265+k)) j"
    and "seed196_152_sample (265+k+192) j = seed196_152_sample (265+k) j"
proof -
  have read: "seed196_152_sample (265+n) j = phase_digit (seed196_152_sink_phase (265+n)) j" for n
  proof -
    have member: "seed196_152_node (seed196_152_row (265+n)) (0+265+n) \<in> sink"
      by (rule seed196_152_sink_future[where physical=seed196_152_row and origin=0 and transition=transition,
        OF entry step closed])
    note emitted = singleton[OF member[unfolded seed196_152_node_def] phase]
    show ?thesis using emitted by (simp only: bound[OF phase wide[OF phase]] seed196_152_node_def seed196_152_sink_phase_def add.assoc)
  qed
  show "seed196_152_sample (265+k) j = phase_digit (seed196_152_sink_phase (265+k)) j" by (rule read)
  have shift: "seed196_152_sink_phase (265+(k+192)) = seed196_152_sink_phase (265+k)"
    unfolding seed196_152_sink_phase_def by (simp only: add.assoc[symmetric] mod_add_self2)
  show "seed196_152_sample (265+k+192) j = seed196_152_sample (265+k) j"
    using read[of "k+192"] read[of k] shift by (simp only: add.assoc)
qed

text \<open>The seed-151 rail uses phase zero at tick 3005, so its rail
selector has odd offset 11 at tick 3016. The physical interpretation of that
selector as the fixture's inlet is a separate obligation. The finite aperture
certificate, driver-to-transition mapping, and physical width remain assumptions.\<close>

lemma seed196_151_driver_384:
  "rail_digit False 151 ((reflected_physical_word 2 ^^ (3016+k+384)) [6,9,1]) (11+k+384) =
   rail_digit False 151 ((reflected_physical_word 2 ^^ (3016+k)) [6,9,1]) (11+k)"
  using seed196_cut151_period384[of "11+k"]
  by (simp add: rail_digit_def add.assoc add.commute)

lemma seed196_151_inlet_physical:
  "rail_digit False 151 ((reflected_physical_word 2 ^^ (3016+k)) [6,9,1]) (11+k) =
   rail_digit True 151 ((reflected_physical_word 2 ^^ (3016+k)) [6,9,1]) k"
  by (simp add: rail_digit_def)

lemma seed196_152_inlet_is_adjacent:
  assumes "151 \<le> length w"
  shows "(if even t then rev w else w) ! 150 = rail_digit True 151 w t"
  by (simp add: rail_digit_def)

lemma seed196_152_physical_width:
  "169 \<le> length ((reflected_physical_word 2 ^^ j) (seed196_152_row k))"
proof -
  have offset: "3016 + 4*k + j = 3005 + (11 + 4*k + j)" by arith
  have target: "(reflected_physical_word 2 ^^ j) (seed196_152_row k) =
    (reflected_physical_word 2 ^^ (3005 + (11 + 4*k + j))) [6,9,1]"
  proof -
    have ticks: "3005 + (11 + 4*k + j) = j + (3016 + 4*k)" by arith
    show ?thesis unfolding seed196_152_row_def
      by (simp only: ticks funpow_add comp_apply)
  qed
  note full = seed196_cut151_future[of "11 + 4*k + j", THEN conjunct1]
  show ?thesis using full by (simp only: target; arith)
qed

ML \<open>
 val checked = @{thms seed196_152_aperture_length seed196_152_aperture_read seed196_152_sink_future seed196_152_physical_recurrence seed196_152_sample_physical seed196_152_conditional_periodic_cut seed196_151_driver_384 seed196_151_inlet_physical seed196_152_inlet_is_adjacent seed196_152_physical_width};
 val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked) then () else error "Untrusted aperture interface";
\<close>
end
