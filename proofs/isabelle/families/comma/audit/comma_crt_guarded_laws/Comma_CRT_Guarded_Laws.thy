theory Comma_CRT_Guarded_Laws
  imports Comma_CRT_Selector_Clock_Bridge
begin

text \<open>The checker composes theorems over whole guarded clock products.
A local split opens one coordinate, and a crossing pulls back the receiving
guard before using either its height or its terminal label.\<close>

fun comma_crt_choose ::
  "nat \<Rightarrow> (nat set \<times> (comma_summary_clock \<Rightarrow> 'a option)) list \<Rightarrow>
    comma_summary_clock \<Rightarrow> 'a option" where
  "comma_crt_choose axis [] c = None"
| "comma_crt_choose axis ((allowed, read)#edges) c =
    (if comma_crt_axis c axis \<in> allowed then read c else comma_crt_choose axis edges c)"

lemma comma_crt_choose_hit:
  assumes "\<exists>(m,f)\<in>set edges. comma_crt_axis c axis \<in> m"
    and "\<And>m f. (m,f) \<in> set edges \<Longrightarrow> comma_crt_axis c axis \<in> m
      \<Longrightarrow> f c = expected"
  shows "comma_crt_choose axis edges c = expected"
  using assms
proof (induction edges)
  case Nil
  then show ?case by simp
next
  case (Cons entry rest)
  obtain m read where entry: "entry = (m,read)" by (cases entry) simp
  show ?case
  proof (cases "comma_crt_axis c axis \<in> m")
    case True
    have "read c = expected" by (rule Cons.prems(2)[OF _ True]) (simp add: entry)
    then show ?thesis using True by (simp add: entry)
  next
    case False
    have hit: "\<exists>(m,f)\<in>set rest. comma_crt_axis c axis \<in> m"
      using Cons.prems(1) False by (simp add: entry)
    have tail: "\<And>m f. (m,f) \<in> set rest \<Longrightarrow> comma_crt_axis c axis \<in> m
        \<Longrightarrow> f c = expected"
      by (rule Cons.prems(2)) auto
    have tail_eq: "comma_crt_choose axis rest c = expected"
    proof (rule Cons.IH)
      show "\<exists>(m,f)\<in>set rest. comma_crt_axis c axis \<in> m" by (rule hit)
    next
      fix m f assume "(m,f) \<in> set rest" "comma_crt_axis c axis \<in> m"
      then show "f c = expected" by (rule tail)
    qed
    show ?thesis using tail_eq False by (simp add: entry)
  qed
qed

lemma comma_crt_weaken_box:
  assumes "c \<in> comma_crt_box narrow" "length wide = 4"
    and wider: "\<forall>i<4. narrow ! i \<subseteq> wide ! i"
  shows "c \<in> comma_crt_box wide"
proof -
  have member: "\<And>i. i < 4 \<Longrightarrow> comma_crt_axis c i \<in> narrow ! i"
    using assms(1) by (auto simp: comma_crt_box_def)
  have "\<And>i. i < 4 \<Longrightarrow> comma_crt_axis c i \<in> wide ! i"
    using wider member by blast
  then show ?thesis using assms(2) by (simp add: comma_crt_box_def)
qed

lemma comma_crt_child_intro:
  assumes "c \<in> comma_crt_box masks" "axis < 4" "comma_crt_axis c axis \<in> m"
  shows "c \<in> comma_crt_child masks axis m"
  using assms by (auto simp: comma_crt_child_def comma_crt_box_def nth_list_update split: if_splits)

lemma comma_crt_choose_box:
  assumes axis: "axis < 4"
    and cover: "masks ! axis \<subseteq> \<Union>(fst ` set edges)"
    and children: "\<And>m read c. (m,read) \<in> set edges
      \<Longrightarrow> c \<in> comma_crt_child masks axis (m \<inter> masks ! axis) \<Longrightarrow> read c = wanted c"
    and inside: "c \<in> comma_crt_box masks"
  shows "comma_crt_choose axis edges c = wanted c"
proof (rule comma_crt_choose_hit)
  have lane: "comma_crt_axis c axis \<in> masks ! axis"
    using inside axis by (auto simp: comma_crt_box_def)
  have "comma_crt_axis c axis \<in> \<Union>(fst ` set edges)"
    by (rule subsetD[OF cover lane])
  then obtain edge where edge: "edge \<in> set edges" "comma_crt_axis c axis \<in> fst edge"
    by blast
  obtain m read where pair: "edge = (m,read)" by (cases edge) simp
  show "\<exists>(m,f)\<in>set edges. comma_crt_axis c axis \<in> m"
    using edge unfolding pair by auto
  fix m read assume edge: "(m,read) \<in> set edges" and selected: "comma_crt_axis c axis \<in> m"
  show "read c = wanted c"
  proof (rule children[OF edge])
    have lane: "comma_crt_axis c axis \<in> masks ! axis"
      using inside axis by (auto simp: comma_crt_box_def)
    show "c \<in> comma_crt_child masks axis (m \<inter> masks ! axis)"
      using selected lane by (intro comma_crt_child_intro[OF inside axis]) simp
  qed
qed

text \<open>The selector only inspects its owning coordinate.  In particular,
transporting a receiving selector need not construct a four-port image box.\<close>

lemma comma_crt_choose_on_lane:
  assumes lane: "comma_crt_axis c axis \<in> lane"
    and child: "(active, read) \<in> set edges"
    and covers: "lane \<subseteq> active"
    and unique: "\<And>m f. (m,f) \<in> set edges \<Longrightarrow> m \<inter> lane \<noteq> {}
      \<Longrightarrow> f = read"
  shows "comma_crt_choose axis edges c = read c"
proof (rule comma_crt_choose_hit)
  have selected: "comma_crt_axis c axis \<in> active" by (rule subsetD[OF covers lane])
  show "\<exists>(m,f)\<in>set edges. comma_crt_axis c axis \<in> m"
    using child selected by blast
  fix m f
  assume stored: "(m,f) \<in> set edges" and hit: "comma_crt_axis c axis \<in> m"
  have "f = read" by (rule unique[OF stored]) (use lane hit in blast)
  then show "f c = read c" by simp
qed

lemma comma_crt_box_lane:
  assumes "c \<in> comma_crt_box masks" "axis < 4"
  shows "comma_crt_axis c axis \<in> masks ! axis"
  using assms by (auto simp: comma_crt_box_def)

lemma comma_crt_choose_on_edge:
  assumes inside: "c \<in> comma_crt_box masks" and axis: "axis < 4"
    and child: "(active, read) \<in> set edges"
    and covers: "masks ! axis \<subseteq> active"
    and unique: "\<And>m f. (m,f) \<in> set edges \<Longrightarrow> m \<inter> masks ! axis \<noteq> {}
      \<Longrightarrow> f = read"
  shows "comma_crt_choose axis edges c = read c"
  by (rule comma_crt_choose_on_lane[OF comma_crt_box_lane[OF inside axis] child covers unique])

lemma comma_crt_choose_covered:
  assumes guard: "c \<in> comma_crt_box masks" and axis: "axis < 4"
    and cover: "\<Union>(fst ` set edges) = masks ! axis"
    and children: "list_all (\<lambda>entry. snd entry c \<noteq> None) edges"
  shows "comma_crt_choose axis edges c \<noteq> None"
proof -
  have "comma_crt_axis c axis \<in> masks ! axis"
    by (rule comma_crt_box_lane[OF guard axis])
  then have "comma_crt_axis c axis \<in> \<Union>(fst ` set edges)"
    by (simp only: cover)
  then have "\<exists>entry\<in>set edges. comma_crt_axis c axis \<in> fst entry"
    unfolding Union_iff image_iff by blast
  with children show ?thesis
  proof (induction edges)
    case Nil
    then show ?case by simp
  next
    case (Cons entry rest)
    then show ?case by (cases entry) (auto simp: list_all_iff)
  qed
qed

lemma comma_crt_box_lane_into:
  assumes inside: "c \<in> comma_crt_box masks" and axis: "axis < 4"
    and cover: "masks ! axis \<subseteq> lane"
  shows "comma_crt_axis c axis \<in> lane"
  using comma_crt_box_lane[OF inside axis] cover by blast

lemma comma_crt_guarded_join:
  assumes len: "length masks = 4" and axis: "axis < 4"
    and cover: "\<Union>children = masks ! axis"
    and checked: "\<And>part c. part \<in> children \<Longrightarrow>
      c \<in> comma_crt_child masks axis part \<Longrightarrow> P c"
    and inside: "c \<in> comma_crt_box masks"
  shows "P c"
proof -
  have "c \<in> (\<Union>part\<in>children. comma_crt_child masks axis part)"
    using inside by (simp only: comma_crt_partition_covers[OF len axis cover])
  then obtain part where "part \<in> children" "c \<in> comma_crt_child masks axis part" by blast
  then show ?thesis by (rule checked)
qed


lemma comma_crt_guarded_join_list:
  assumes len: "length masks = 4" and axis: "axis < 4"
    and cover: "\<Union>(set parts) = masks ! axis"
    and checked: "list_all (\<lambda>part. c \<in> comma_crt_child masks axis part \<longrightarrow> P c) parts"
    and inside: "c \<in> comma_crt_box masks"
  shows "P c"
proof -
  have "c \<in> (\<Union>part\<in>set parts. comma_crt_child masks axis part)"
    using inside by (simp only: comma_crt_partition_covers[OF len axis cover])
  then obtain part where "part \<in> set parts" "c \<in> comma_crt_child masks axis part" by blast
  then show ?thesis using checked by (auto simp: list_all_iff)
qed

lemma comma_crt_full_clock_box:
  "comma_crt_box [{..<4}, {..<3}, {..<7}, {..<11}] = Collect comma_summary_clock_admitted"
  by (auto simp: comma_crt_box_def comma_crt_all_four comma_crt_axis_def
    comma_summary_clock_admitted_def split: prod.splits)

lemma comma_crt_full_box_admitted:
  "c \<in> comma_crt_box [{0,1,2,3}, {0,1,2}, {0,1,2,3,4,5,6},
      {0,1,2,3,4,5,6,7,8,9,10}] \<longleftrightarrow> comma_summary_clock_admitted c"
proof -
  have ports: "({..<4} :: nat set) = {0,1,2,3}" "({..<3} :: nat set) = {0,1,2}"
    "({..<7} :: nat set) = {0,1,2,3,4,5,6}"
    "({..<11} :: nat set) = {0,1,2,3,4,5,6,7,8,9,10}"
    by (auto; arith)+
  show ?thesis by (simp only: ports[symmetric] comma_crt_full_clock_box mem_Collect_eq)
qed

lemma comma_crt_next_clock_shift:
  "comma_crt_shifted_clock 1 c = comma_summary_clock_next c"
proof -
  have nat_step: "nat (int n + 1) = Suc n" for n
    by (simp only: of_nat_Suc[symmetric] nat_int)
  show ?thesis by (cases c)
    (simp add: comma_crt_shifted_clock_def comma_crt_shifted_axis_def
      comma_crt_axis_def comma_summary_clock_next_def nat_mod_distrib nat_step split: prod.splits)
qed

lemma comma_crt_next_axis:
  assumes "axis < 4"
  shows "comma_crt_axis (comma_summary_clock_next c) axis =
    (comma_crt_axis c axis + 1) mod ([4,3,7,11] ! axis)"
proof -
  have "axis = 0 \<or> axis = 1 \<or> axis = 2 \<or> axis = 3" using assms by arith
  then show ?thesis by (cases c)
    (auto simp: comma_crt_axis_def comma_summary_clock_next_def split: prod.splits)
qed

lemma comma_crt_next_lane:
  assumes inside: "c \<in> comma_crt_box masks" and axis: "axis < 4"
    and transport: "\<And>v. v \<in> masks ! axis \<Longrightarrow>
      (v+1) mod ([4,3,7,11] ! axis) \<in> lane"
  shows "comma_crt_axis (comma_summary_clock_next c) axis \<in> lane"
  using transport[OF comma_crt_box_lane[OF inside axis]]
    comma_crt_next_axis[OF axis, of c] by simp

lemma comma_crt_next_box:
  assumes "c \<in> comma_crt_box here" "length receiving = 4"
    and selected: "\<And>i a. i < 4 \<Longrightarrow> a \<in> here ! i \<Longrightarrow>
      (a+1) mod ([4,3,7,11] ! i) \<in> receiving ! i"
  shows "comma_summary_clock_next c \<in> comma_crt_box receiving"
proof -
  have "\<And>i. i < 4 \<Longrightarrow>
      comma_crt_axis (comma_summary_clock_next c) i \<in> receiving ! i"
    using assms(1) selected
    by (auto simp: comma_crt_box_def comma_crt_next_axis)
  then show ?thesis using assms(2) by (simp add: comma_crt_box_def)
qed

lemma comma_crt_summary_stop_region:
  assumes control: "\<And>c. c \<in> comma_crt_box masks \<Longrightarrow>
      control c x = Comma_Summary_Stop label"
    and local_read: "\<And>c. c \<in> comma_crt_box masks \<Longrightarrow> summary c x = (0,label)"
    and inside: "c \<in> comma_crt_box masks"
  shows "comma_summary_graph_step control summary c x"
  using control[OF inside] local_read[OF inside] by (simp add: comma_summary_graph_step_def)

lemma comma_crt_summary_cross_region:
  assumes target: "y \<in> set comma_offset_representatives"
    and control: "\<And>c. c \<in> comma_crt_box masks \<Longrightarrow>
      control c x = Comma_Summary_Cross y"
    and local_read: "\<And>c. c \<in> comma_crt_box masks \<Longrightarrow>
      summary c x = (Suc height,label)"
    and receiver: "\<And>d. d \<in> comma_crt_box receiving \<Longrightarrow>
      summary d y = (height,label)"
    and len: "length receiving = 4"
    and transport: "comma_crt_box masks \<subseteq> comma_crt_box (comma_crt_shifted_masks 1 receiving)"
    and inside: "c \<in> comma_crt_box masks"
  shows "comma_summary_graph_step control summary c x"
proof -
  have shifted_membership: "c \<in> comma_crt_box (comma_crt_shifted_masks 1 receiving)"
    by (rule subsetD[OF transport inside])
  have pullback: "c \<in> vimage (comma_crt_shifted_clock 1) (comma_crt_box receiving)"
    using shifted_membership by (simp only: comma_crt_shift_box_axes[OF len])
  have in_receiver: "comma_summary_clock_next c \<in> comma_crt_box receiving"
    using pullback by (simp only: vimage_eq comma_crt_next_clock_shift)
  show ?thesis
    using target control[OF inside] local_read[OF inside] receiver[OF in_receiver]
    by (simp add: comma_summary_graph_step_def)
qed

lemma comma_crt_source_move:
  assumes "comma_finite_step (r mod 924) source = move"
  shows "comma_summary_chart_control r source =
    (case move of
       Comma_Next target \<Rightarrow>
         if comma_round_crossing source target then Comma_Round_Cross target
         else comma_summary_chart_control r target
     | Comma_Fork a d \<Rightarrow> Comma_Round_Fork a d
     | Comma_Landmine d \<Rightarrow> Comma_Round_Landmine d
     | Comma_Invalid \<Rightarrow> Comma_Round_Invalid)"
  by (subst comma_summary_chart_control.simps) (simp only: assms)

lemma comma_crt_source_entry_weighted:
  fixes f d x h residue :: nat
  assumes sector: "1 \<le> f" "f \<le> 9" and offset: "x \<le> 98"
    and period: "P = comma_finite_period f (x mod 10)" "P > 0"
    and selected: "comma_crt_entry_selector P (comma_cyclotomic_clock_of (r mod 924)) d = residue"
    and child: "h = 1 + comma_finite_guard_extra f + nat
      ((int residue - int x - int (1 + comma_finite_guard_extra f)) mod int P)"
  shows "comma_weighted_step (r mod 924) (Comma_Entry f d x) =
    Comma_WNext (Comma_Near f d h)
      (Comma_Chart_Weight (comma_cycle_length f) d (- int (comma_cycle_length f * (x+h))) P)"
proof -
  have room: "comma_finite_headroom f (r mod 924) d x = h"
    using comma_crt_entry_headroom_exact[OF sector, of "r mod 924" d x]
      selected child period(1) by simp
  show ?thesis using sector offset period room
    by (simp add: comma_weighted_step_def comma_weighted_step_with_headroom_def Let_def)
qed

lemma comma_crt_source_entry:
  fixes f d x h residue :: nat
  assumes sector: "1 \<le> f" "f \<le> 9" and offset: "x \<le> 98"
    and period: "P = comma_finite_period f (x mod 10)" "P > 0"
    and selected: "comma_crt_entry_selector P (comma_cyclotomic_clock_of (r mod 924)) d = residue"
    and child: "h = 1 + comma_finite_guard_extra f + nat
      ((int residue - int x - int (1 + comma_finite_guard_extra f)) mod int P)"
  shows "comma_summary_chart_control r (Comma_Entry f d x) =
    comma_summary_chart_control r (Comma_Near f d h)"
proof -
  have move: "comma_finite_step (r mod 924) (Comma_Entry f d x) =
      Comma_Next (Comma_Near f d h)"
    using comma_crt_source_entry_weighted[OF sector offset period selected child]
    by (simp only: comma_finite_step_is_erasure comma_erase_weight.simps)
  show ?thesis using comma_crt_source_move[OF move]
    by (simp add: comma_round_crossing_def)
qed

lemma comma_crt_source_entry_box:
  fixes f d x h residue :: nat
  assumes guard: "comma_summary_clock_of (r mod 924) \<in> comma_crt_box masks"
    and read: "\<And>c. c \<in> comma_crt_box masks \<Longrightarrow>
      comma_crt_entry_selector P (comma_crt_clock_record c) d = residue"
    and sector: "1 \<le> f" "f \<le> 9" and offset: "x \<le> 98"
    and period: "P = comma_finite_period f (x mod 10)" "P > 0"
    and destination: "h = 1 + comma_finite_guard_extra f + nat
      ((int residue - int x - int (1 + comma_finite_guard_extra f)) mod int P)"
  shows "comma_summary_chart_control r (Comma_Entry f d x) =
    comma_summary_chart_control r (Comma_Near f d h)"
proof -
  have issued:
    "comma_crt_entry_selector P (comma_cyclotomic_clock_of (r mod 924)) d = residue"
    using read[OF guard] by simp
  show ?thesis by (rule comma_crt_source_entry[OF sector offset period issued destination])
qed

lemma comma_crt_source_near:
  assumes step: "comma_finite_step 0 (Comma_Near f d h) = move"
  shows "comma_summary_chart_control r (Comma_Near f d h) =
    (case move of
       Comma_Next target \<Rightarrow>
         if comma_round_crossing (Comma_Near f d h) target then Comma_Round_Cross target
         else comma_summary_chart_control r target
     | Comma_Fork a delta \<Rightarrow> Comma_Round_Fork a delta
     | Comma_Landmine delta \<Rightarrow> Comma_Round_Landmine delta
     | Comma_Invalid \<Rightarrow> Comma_Round_Invalid)"
proof -
  have "comma_finite_step (r mod 924) (Comma_Near f d h) = move"
    using step by (simp only: comma_near_control_formula)
  then show ?thesis by (rule comma_crt_source_move)
qed

definition comma_crt_near_increment :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "comma_crt_near_increment f H =
    (let d = (10 - H mod 10) mod 10; low = 10*d + f in
      if f < 9 then
        (if H > low+1 then low else if H = low+1 then 0 else low+1)
      else if H > 10*d+9 then 10*d+9
      else if H \<le> 10*d+1 then 10*d+1 else 0)"

lemma comma_crt_near_increment_exact:
  fixes p f delta H :: nat
  assumes f: "1 \<le> f" "f \<le> 9" and exp: "5 \<le> p"
    and headroom: "1 \<le> H" "H \<le> 540"
    and step: "comma_finite_step (p mod 924) (Comma_Near f delta H) = Comma_Next next"
  shows "comma_chart_value p next =
    comma_chart_value p (Comma_Near f delta H) + comma_crt_near_increment f H"
proof -
  let ?k = "comma_chart_value p (Comma_Near f delta H)"
  have sector: "comma_sector f (p+delta) ?k"
    by (rule comma_near_chart_checked_sector[OF f exp headroom])
  have head: "comma_headroom f (p+delta) ?k = H"
    by (rule comma_near_chart_headroom[OF sector]) simp_all
  have total: "?k + H = (f+1) * 10^(p+delta)"
    using comma_sector_headroom[OF sector] head by simp
  have digit: "?k mod 10 = (10-H mod 10) mod 10"
    using total exp by (intro comma_near_chart_digit[OF total]) simp
  have observed: "comma_large_children f (p+delta) ?k =
      [?k + comma_crt_near_increment f H]"
    using f head digit step
    by (cases "f < 9"; auto simp: comma_large_children_def comma_crt_near_increment_def
      comma_near_control_formula Let_def split: if_splits)
  show ?thesis
    using observed comma_near_chart_next_literal(3)[OF f exp headroom step] by simp
qed

definition comma_crt_chart_projection ::
  "nat \<Rightarrow> comma_round_result \<Rightarrow> comma_summary_control" where
  "comma_crt_chart_projection r result =
    comma_project_summary_control (comma_decade_decode r result)"

text \<open>Only the checked local equations and closure of the source charts
are used by this certificate lemma. The measure establishes uniqueness of
the projection and is independent of the proposed decision nodes.\<close>

lemma comma_crt_chart_projection_certificate:
  fixes read :: "comma_finite_position \<Rightarrow> comma_summary_control"
  assumes member: "source \<in> charts"
    and rows: "\<And>current. current \<in> charts \<Longrightarrow>
      (case comma_finite_step (r mod 924) current of
         Comma_Next target \<Rightarrow>
           if comma_round_crossing current target then
             read current = comma_crt_chart_projection r (Comma_Round_Cross target)
           else target \<in> charts \<and> read current = read target
       | Comma_Fork a delta \<Rightarrow>
           read current = comma_crt_chart_projection r (Comma_Round_Fork a delta)
       | Comma_Landmine delta \<Rightarrow>
           read current = comma_crt_chart_projection r (Comma_Round_Landmine delta)
       | Comma_Invalid \<Rightarrow>
           read current = comma_crt_chart_projection r Comma_Round_Invalid)"
  shows "read source = comma_crt_chart_projection r (comma_summary_chart_control r source)"
  using member
proof (induction source rule: measure_induct_rule[where f=comma_round_measure])
  case (less current)
  note local = rows[OF less.prems]
  note control = comma_summary_chart_control.simps[of r current]
  show ?case
  proof (cases "comma_finite_step (r mod 924) current")
    case (Comma_Next target)
    show ?thesis
    proof (cases "comma_round_crossing current target")
      case True
      show ?thesis using local control
        by (simp only: Comma_Next comma_finite_move.case True if_True)
    next
      case False
      have successor: "target \<in> charts" "read current = read target"
        using local by (simp_all only: Comma_Next comma_finite_move.case False if_False)
      have decrease: "comma_round_measure target < comma_round_measure current"
        by (rule comma_round_next_decreases[OF Comma_Next False])
      have child: "read target =
        comma_crt_chart_projection r (comma_summary_chart_control r target)"
        by (rule less.IH[OF decrease successor(1)])
      show ?thesis
        by (simp only: control Comma_Next comma_finite_move.case False if_False successor(2) child)
    qed
  qed (use local control in \<open>auto simp only: comma_finite_move.case\<close>)+
qed

lemma comma_crt_chart_certificate_root:
  assumes "read (Comma_Entry 1 0 x) =
    comma_crt_chart_projection r (comma_summary_chart_control r (Comma_Entry 1 0 x))"
  shows "read (Comma_Entry 1 0 x) =
    comma_project_summary_control (comma_decade_control (Comma_Decade r x))"
  using assms comma_summary_chart_decade_control_exact
  unfolding comma_summary_chart_decade_control_def comma_crt_chart_projection_def by simp

lemma comma_crt_chart_readout:
  assumes chart: "comma_summary_chart_control r (Comma_Entry 1 0 x) = result"
  shows "comma_decade_control (Comma_Decade r x) = comma_decade_decode r result"
proof -
  obtain n t out where close:
    "comma_round_close r (Comma_Entry 1 0 x) = (n,t,out)"
    by (cases "comma_round_close r (Comma_Entry 1 0 x)") auto
  have "out = result" using chart comma_summary_chart_control_refines[of r "Comma_Entry 1 0 x"]
    by (simp only: close prod.sel)
  then show ?thesis by (simp only: comma_decade_control.simps close prod.case)
qed

lemma comma_crt_range_lift:
  assumes "x = y" "y \<in> child" "child \<subseteq> parent"
  shows "x \<in> parent"
  using assms by blast

ML \<open>
  val guarded = @{thms comma_crt_range_lift comma_crt_choose_covered comma_crt_full_box_admitted
    comma_crt_weaken_box comma_crt_choose_box comma_crt_choose_on_edge comma_crt_choose_on_lane
    comma_crt_box_lane comma_crt_box_lane_into comma_crt_next_lane
    comma_crt_guarded_join comma_crt_guarded_join_list
    comma_crt_full_clock_box
    comma_crt_next_clock_shift comma_crt_next_axis comma_crt_next_box
    comma_crt_summary_stop_region comma_crt_summary_cross_region
    comma_crt_source_move comma_crt_source_entry_weighted comma_crt_source_entry
    comma_crt_source_entry_box comma_crt_source_near comma_crt_near_increment_exact
    comma_crt_chart_projection_certificate comma_crt_chart_certificate_root comma_crt_chart_readout};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "guarded CRT decision and output transport" guarded;
\<close>

end
