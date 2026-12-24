import Kagome

/-! Run with lake env lean Inspect.lean to expose the remaining assumptions. -/

#print Kagome.Guide.PatchData
#print Kagome.Guide.SpectralData
#print Kagome.Triangle.Groups
#print Kagome.Guide.Model
#print Kagome.Guide.Estimates
#print Kagome.Paper.Estimates
#check Kagome.Triangle.groupBound
#check Kagome.Guide.commonRadius
#check Kagome.Guide.uniformFromModel
#check Kagome.Guide.oneExtraFromModel
#check Kagome.Guide.fieldFromModel
#check Kagome.Paper.eq22
#check Kagome.Paper.eq23
#check Kagome.Controls.inhabited
#check Kagome.Controls.volumeAtSize

-- Algebraic scope of the disk routing step.
#print Kagome.Disk.Patch
#print Kagome.Disk.Regular
#print Kagome.Disk.FaceEquations
#print Kagome.Disk.Expansion
#print Kagome.Disk.Assignment
#print Kagome.Disk.Route
#print Kagome.Disk.Routing
#check Kagome.Disk.polarize
#check Kagome.Disk.routeFromExpansion
#check Kagome.Disk.singleProductSuffices
#check Kagome.Disk.degreeCap
#check Kagome.Disk.Examples.singleOpen
#check Kagome.Disk.Examples.twoRoutes
#check Kagome.Disk.Examples.throughMiddle
#check Kagome.Disk.Examples.impossiblePair
#check Kagome.Disk.Examples.sixSpokes

-- Cut-product theorem and the exact terminal space
set_option pp.funBinderTypes true
#print Kagome.Disk.mark
#print Kagome.Disk.cutForm
#print Kagome.Span.Zone
#print Kagome.Span.diff
#print Kagome.Span.Net
#print Kagome.Span.Walk
#print Kagome.Span.unitNet
#print Kagome.Span.Connected
#print Kagome.Span.distance
#print Kagome.Span.onLine
#print Kagome.Span.Line
#print Kagome.Span.Cap
#print Kagome.Span.DisjointCuts
#print Kagome.Span.Formula
#print Kagome.Span.Hom
#print Kagome.Span.Block
#print Kagome.Span.Fits
#print Kagome.Span.Built
#print Kagome.Span.Represents
#print Kagome.Span.Admits
#print Kagome.Span.Domain
#print Kagome.Span.allowed

#check Kagome.Span.evalLine
#check Kagome.Span.polynomialSpanning
#check Kagome.Span.spanning
#check Kagome.Span.allowed_iff
#check Kagome.Span.cutBasis

#print Kagome.Span.bd
#print Kagome.Span.face
#print Kagome.Span.ExactFaces
#print Kagome.Span.KillsCycles
#print Kagome.Span.edges
#print Kagome.Span.Output

#check Kagome.Span.boundaryFace
#check Kagome.Span.exact_iff
#check Kagome.Span.descent_iff
#check Kagome.Span.descend
#check Kagome.Span.expansionOfCycles
#check Kagome.Span.routeOfCycles
#check Kagome.Span.expansionFromFaces
#check Kagome.Span.routeFromFaces
#check Kagome.Span.singleFromFaces

#print Kagome.Span.Grid.Vertex
#print Kagome.Span.Grid.Edge
#print Kagome.Span.Grid.Triangle
#print Kagome.Span.Grid.grid
#print Kagome.Span.CoeffEq

#check Kagome.Span.Grid.gridExact
#check Kagome.Span.Grid.gridRegular
#check Kagome.Span.Grid.gridExpansion
#check Kagome.Span.Grid.gridRouting
#check Kagome.Span.Grid.gridSingle
#check Kagome.Span.Grid.gridSupport
#check Kagome.Span.liftWords
#check Kagome.Span.readWords
#check Kagome.Span.gridWordSupport
#check Kagome.Span.Tests.fourthPower
#check Kagome.Span.Tests.threeTooFew
#check Kagome.Span.Tests.middleMark
#check Kagome.Span.Tests.possible
#check Kagome.Span.Tests.impossible

-- Physical spin identification
#print Kagome.Spin.State
#print Kagome.Spin.Op
#print Kagome.Spin.raise
#print Kagome.Spin.lower
#print Kagome.Spin.number
#print Kagome.Spin.sx
#print Kagome.Spin.sy
#print Kagome.Spin.sz
#print Kagome.Spin.bra
#print Kagome.Spin.mass
#print Kagome.Spin.exchange
#print Kagome.Spin.fieldFace
#print Kagome.Spin.H
#print Kagome.Spin.pol
#print Kagome.Spin.relative
#print Kagome.Spin.Q
#print Kagome.Spin.Qdag
#print Kagome.Spin.localK
#print Kagome.Spin.K
#print Kagome.Spin.energy
#print Kagome.Spin.Sector
#print Kagome.Spin.project
#print Kagome.Spin.flips
#print Kagome.Spin.listed
#print Kagome.Spin.words
#print Kagome.Spin.Cancels
#print Kagome.Spin.Ground
#print Kagome.Spin.mean
#print Kagome.Spin.Hermitian
#print Kagome.Spin.Conserves

#check Kagome.Spin.sz_apply
#check Kagome.Spin.xy_identity
#check Kagome.Spin.adjoint
#check Kagome.Spin.Q_adjoint
#check Kagome.Spin.face_identity
#check Kagome.Spin.shift_identity
#check Kagome.Spin.pol_eigen
#check Kagome.Spin.grid_pol
#check Kagome.Spin.gram
#check Kagome.Spin.energy_formula
#check Kagome.Spin.energy_nonneg
#check Kagome.Spin.no_pair
#check Kagome.Spin.kernel_iff
#check Kagome.Spin.energy_zero_iff
#check Kagome.Spin.sector_number
#check Kagome.Spin.kernel_project
#check Kagome.Spin.H_hermitian
#check Kagome.Spin.K_conserves
#check Kagome.Spin.H_conserves

#print Kagome.Spin.physicalSpace
#print Kagome.Spin.solutionSpace

#check Kagome.Spin.kernel_coeff
#check Kagome.Spin.kernelEquiv
#check Kagome.Spin.kernelEquiv_apply
#check Kagome.Spin.ground_iff
#check Kagome.Spin.ket_kernel
#check Kagome.Spin.gridKernel
#check Kagome.Spin.gridEnergy
#check Kagome.Spin.gridPhysical
#check Kagome.Spin.gridGround

#print Kagome.Spin.rim
#print Kagome.Spin.uniformH
#print Kagome.Spin.uniformPol
#print Kagome.Spin.uniformK
#print Kagome.Spin.Avoids
#print Kagome.Spin.Misses
#print Kagome.Spin.blocked

#check Kagome.Spin.uniform_shift
#check Kagome.Spin.uniform_hermitian
#check Kagome.Spin.uniform_conserves
#check Kagome.Spin.uniform_kernel
#check Kagome.Spin.uniform_ground
#check Kagome.Spin.gridBlocked
#check Kagome.Spin.gridUniformKernel
#check Kagome.Spin.gridUniformGround
#check Kagome.Spin.Tests.bottom_open
#check Kagome.Spin.Tests.bottom_uniform
#check Kagome.Spin.Tests.not_a_basis_ground
#check Kagome.Spin.Tests.pair_excluded
#check Kagome.Spin.Tests.spoke_uniform

-- Embedded patches and the local spectral estimate.

#print Kagome.Projection.Exterior
#print Kagome.Projection.inside
#print Kagome.Projection.outside
#print Kagome.Projection.joinWord
#print Kagome.Projection.slice
#print Kagome.Projection.extendOp
#print Kagome.Projection.selected
#print Kagome.Projection.selectedH
#print Kagome.Projection.cost
#print Kagome.Projection.Hilb
#print Kagome.Projection.coords
#print Kagome.Projection.matrixK
#print Kagome.Projection.zeroSpace
#print Kagome.Projection.kernelProj
#print Kagome.Projection.excited
#print Kagome.Projection.gap
#print Kagome.Projection.projection
#print Kagome.Projection.Routable
#print Kagome.Projection.failure
#print Kagome.Projection.failureMass
#print Kagome.Projection.forbidden
#print Kagome.Projection.Chart
#print Kagome.Projection.occurs
#print Kagome.Projection.Overlap
#print Kagome.Projection.factor

#check Kagome.Projection.wordEquiv
#check Kagome.Projection.slice_raise
#check Kagome.Projection.slice_lower
#check Kagome.Projection.slice_number
#check Kagome.Projection.split_mass
#check Kagome.Projection.split_bra
#check Kagome.Projection.selected_eq
#check Kagome.Projection.selected_energy
#check Kagome.Projection.split_cost
#check Kagome.Projection.norm_coords
#check Kagome.Projection.kernelProj_fixed
#check Kagome.Projection.gap_first
#check Kagome.Projection.patch_residual
#check Kagome.Projection.projection_idempotent
#check Kagome.Projection.projection_hermitian
#check Kagome.Projection.projection_range
#check Kagome.Projection.residual_orthogonal
#check Kagome.Projection.projection_conserves
#check Kagome.Projection.mass_split_projection
#check Kagome.Projection.embedded_residual
#check Kagome.Projection.embedded_kernel
#check Kagome.Projection.grid_first
#check Kagome.Projection.sector_support
#check Kagome.Projection.failure_iff
#check Kagome.Projection.forbidden_expectation
#check Kagome.Projection.operator_order
#check Kagome.Projection.failure_le_residual
#check Kagome.Projection.failure_bound
#check Kagome.Projection.physical_rectangle
#check Kagome.Projection.inside_host
#check Kagome.Projection.spectral
#check Kagome.Projection.family_bound
#check Kagome.Projection.physical_family

#print Kagome.Projection.Periodic.Site
#print Kagome.Projection.Periodic.Face
#print Kagome.Projection.Periodic.torus
#print Kagome.Projection.Periodic.offset
#print Kagome.Projection.Periodic.Fits
#print Kagome.Projection.Periodic.SystoleAtLeast
#print Kagome.Projection.Periodic.sites
#print Kagome.Projection.Periodic.faces
#print Kagome.Projection.Periodic.translates

#check Kagome.Projection.Periodic.fits_of_systole
#check Kagome.Projection.Periodic.endpoints
#check Kagome.Projection.Periodic.regular
#check Kagome.Projection.Periodic.two_faces
#check Kagome.Projection.Periodic.torus_field
#check Kagome.Projection.Periodic.exact_overlap
#check Kagome.Projection.Periodic.total_cost
#check Kagome.Projection.Periodic.translateData
#check Kagome.Projection.Periodic.translate_bound
#check Kagome.Projection.Periodic.guide_P
#check Kagome.Projection.Periodic.polarized
#check Kagome.Projection.Periodic.physical_P
#check Kagome.Projection.Periodic.uniform_rectangle
#check Kagome.Projection.Periodic.centered_P

#print Kagome.Projection.doubled
#print Kagome.Projection.floorGap
#print Kagome.Projection.inadmissible

#check Kagome.Projection.controlled
#check Kagome.Projection.doubled_integer
#check Kagome.Projection.doubled_split
#check Kagome.Projection.eigen_product
#check Kagome.Projection.eigen_floor
#check Kagome.Projection.gap_floor
#check Kagome.Projection.sized_residual
#check Kagome.Projection.sized_single
#check Kagome.Projection.rectangular_event
#check Kagome.Projection.mixedData
#check Kagome.Projection.paper_patch
#check Kagome.Projection.explicit_rectangle
#check Kagome.Projection.mixed_rectangles
#check Kagome.Projection.Tests.pair_certain
#check Kagome.Projection.Tests.allowed_costs

-- Physical colors and signed deficits.

-- Assignment
#print Kagome.Color.assign
#check Kagome.Color.assign_end
#check Kagome.Color.assign_hue
#check Kagome.Color.assign_forced
#print Kagome.Color.delivery
#print Kagome.Color.signed
#check Kagome.Color.unit_face
#check Kagome.Color.signed_clear
#check Kagome.Color.signed_witness
#check Kagome.Color.signed_bound
#check Kagome.Color.signed_balance
#check Kagome.Color.signed_real
#check Kagome.Color.one_extra
#check Kagome.Color.compatible_signed
#check Kagome.Color.global_size

-- Balance
#print Kagome.Color.senders
#print Kagome.Color.load
#print Kagome.Color.deficit
#check Kagome.Color.load_sum
#check Kagome.Color.load_cap
#check Kagome.Color.deficit_bounds
#check Kagome.Color.total_load_formula
#check Kagome.Color.total_load
#check Kagome.Color.balance_raw
#check Kagome.Color.balance
#check Kagome.Color.balance_real
#check Kagome.Color.compatible_balance

-- Balls
#print Kagome.Color.ball
#check Kagome.Color.mem_ball
#check Kagome.Color.translated
#check Kagome.Color.volume
#check Kagome.Color.ball_upper
#check Kagome.Color.ball_cover

-- Choice
#print Kagome.Color.Failed
#print Kagome.Color.Best
#check Kagome.Color.compare_colors
#check Kagome.Color.best_exists
#check Kagome.Color.chosen
#check Kagome.Color.chosen_best
#check Kagome.Color.chosen_pass
#check Kagome.Color.tie_first
#check Kagome.Color.nearest_failed
#check Kagome.Color.maximal_distance
#check Kagome.Color.best_global
#check Kagome.Color.constant_choice
#check Kagome.Color.failed_iff
#check Kagome.Color.Failed.mono
#check Kagome.Color.Failed.shift

-- Data
#print Kagome.Color.Bulk.ActiveBounds
#check Kagome.Color.Bulk.window_floor
#check Kagome.Color.Bulk.window_cap
#check Kagome.Color.Bulk.local_estimate
#print Kagome.Color.Bulk.data

-- Events
#print Kagome.Color.Switch
#print Kagome.Color.Defect
#print Kagome.Color.Ambiguous
#check Kagome.Color.clean_pass
#check Kagome.Color.clean_edge
#check Kagome.Color.clean_constant
#check Kagome.Color.clean_ball
#check Kagome.Color.failure_witness
#check Kagome.Color.no_switch
#check Kagome.Color.eventual_failure
#check Kagome.Color.ambiguity_at
#check Kagome.Color.dyadic_switch

-- Faces
#print Kagome.Color.Touch
#print Kagome.Color.corners
#print Kagome.Color.around
#check Kagome.Color.mem_around
#check Kagome.Color.corners_physical
#check Kagome.Color.touch_face
#check Kagome.Color.triple
#check Kagome.Color.hue_triangle
#check Kagome.Color.corners_size
#check Kagome.Color.around_size
#check Kagome.Color.rainbow

-- Hexagon
#print Kagome.Color.segment
#print Kagome.Color.hexagon
#check Kagome.Color.segment_size
#check Kagome.Color.segment_moment
#check Kagome.Color.column
#check Kagome.Color.mem_hexagon
#check Kagome.Color.hexagon_size

-- Holes
#print Kagome.Color.Bulk.F
#print Kagome.Color.Bulk.Z
#print Kagome.Color.Bulk.D
#check Kagome.Color.Bulk.F_bounds
#check Kagome.Color.Bulk.Z_pos
#check Kagome.Color.Bulk.Z_count
#print Kagome.Color.Bulk.Seed
#check Kagome.Color.Bulk.seed_one
#check Kagome.Color.Bulk.unseeded_zero
#check Kagome.Color.Bulk.unseeded_cost
#print Kagome.Color.Bulk.Active
#print Kagome.Color.Bulk.holeCount
#print Kagome.Color.Bulk.H
#check Kagome.Color.Bulk.H_pos
#check Kagome.Color.Bulk.last

-- Locality
#check Kagome.Color.Touch.anchor
#check Kagome.Color.Touch.close
#check Kagome.Color.corner_close
#check Kagome.Color.sender_close

-- Monitor
#check Kagome.Color.ball_lower
#print Kagome.Color.upAnchors
#check Kagome.Color.up_corner
#print Kagome.Color.monitored
#print Kagome.Color.occupied
#check Kagome.Color.monitored_iff
#check Kagome.Color.occupied_card
#check Kagome.Color.supply
#check Kagome.Color.many_triangles

-- Paths
#print Kagome.Color.Adj
#print Kagome.Color.Within
#check Kagome.Color.Adj.symm
#check Kagome.Color.Adj.shift
#check Kagome.Color.Adj.one
#check Kagome.Color.Within.zero
#check Kagome.Color.Within.mono
#check Kagome.Color.Within.append
#check Kagome.Color.Within.symm
#check Kagome.Color.Within.shift
#check Kagome.Color.within_iff
#check Kagome.Color.reachable
#check Kagome.Color.Adj.lift
#check Kagome.Color.Within.lift

-- Periods
#print Kagome.Color.Hue
#check Kagome.Color.hues
#print Kagome.Color.Generated
#print Kagome.Color.Compatible
#print Kagome.Color.Paint
#check Kagome.Color.common_lift
#check Kagome.Color.exists_paint
#check Kagome.Color.paint
#check Kagome.Color.hue_lift
#check Kagome.Color.paint_compatible
#check Kagome.Color.descent
#check Kagome.Color.unique_hue
#check Kagome.Color.hue_onto
#check Kagome.Color.different_steps
#print Kagome.Color.fiber
#check Kagome.Color.fiber_equal
#check Kagome.Color.thrice
#print Kagome.Color.packing
#check Kagome.Color.fiber_size
#check Kagome.Color.centers
#check Kagome.Color.spins

-- Quotient
#print Kagome.Color.Lattice.Plane
#print Kagome.Color.Lattice.preserves
#print Kagome.Color.Lattice.east
#print Kagome.Color.Lattice.north
#check Kagome.Color.Lattice.lift
#check Kagome.Color.Lattice.generated
#check Kagome.Color.Lattice.compatible
#print Kagome.Color.Lattice.coloring
#check Kagome.Color.Lattice.formula
#check Kagome.Color.Lattice.torus_deficit
#check Kagome.Color.Lattice.excess

-- Reserve
#print Kagome.Color.SameExterior
#check Kagome.Color.failed_survives
#check Kagome.Color.reserved_failure
#check Kagome.Color.reserve_exists
#check Kagome.Color.group_unique

-- Scales
#print Kagome.Color.Bulk.tau
#print Kagome.Color.Bulk.radius
#print Kagome.Color.Bulk.inner
#print Kagome.Color.Bulk.outer
#print Kagome.Color.Bulk.edge
#print Kagome.Color.Bulk.middle
#check Kagome.Color.Bulk.end_shell
#check Kagome.Color.Bulk.scale_bounds
#check Kagome.Color.Bulk.inner_min
#check Kagome.Color.Bulk.outer_max
#check Kagome.Color.Bulk.middle_pos
#check Kagome.Color.Bulk.middle_inner
#check Kagome.Color.Bulk.outer_middle

-- Stars
#print Kagome.Color.horizontal
#print Kagome.Color.vertical
#print Kagome.Color.diagonal
#check Kagome.Color.anchored
#check Kagome.Color.anchor_face
#check Kagome.Color.endpoints_h
#check Kagome.Color.endpoints_v
#check Kagome.Color.endpoints_d
#print Kagome.Color.HasColor
#check Kagome.Color.edge_colors
#check Kagome.Color.has_iff
#check Kagome.Color.unique_end
#print Kagome.Color.starAt
#check Kagome.Color.mem_star
#check Kagome.Color.star_size
#check Kagome.Color.disjoint_stars
#check Kagome.Color.disjoint_faces

-- State
#check Kagome.Color.Bulk.sector_total
#check Kagome.Color.Bulk.born_deficit
#check Kagome.Color.Bulk.born_one_extra
#check Kagome.Color.Bulk.average

-- Support
#check Kagome.Color.marked
#check Kagome.Color.mem_marked
#print Kagome.Color.failures
#print Kagome.Color.switches
#print Kagome.Color.defects
#print Kagome.Color.ambiguities
#check Kagome.Color.disjoint_events
#check Kagome.Color.defect_count
#check Kagome.Color.deterministic_cover
#check Kagome.Color.empty_iff_global
#check Kagome.Color.absolute_near
#check Kagome.Color.absolute_total
#check Kagome.Color.global_imbalance
#check Kagome.Color.defect_required
#check Kagome.Color.only_switches

-- Tests
#print Kagome.Color.Pass
#print Kagome.Color.PassBall
#print Kagome.Color.Global
#check Kagome.Color.center_iff
#check Kagome.Color.global_iff
#check Kagome.Color.pass_local
#print Kagome.Color.EdgeType
#check Kagome.Color.PassBall.shrink
#check Kagome.Color.PassBall.neighbor
#check Kagome.Color.pair_type
#check Kagome.Color.forced_side
#check Kagome.Color.two_pass_unique
#check Kagome.Color.global_iff_stars
#check Kagome.Color.two_global_iff

-- Volume
#check Kagome.Color.plane_walk
#print Kagome.Color.location
#check Kagome.Color.ball_image
#check Kagome.Color.volume_upper
#check Kagome.Color.lift_injective
#check Kagome.Color.volume_exact

-- Windows
#check Kagome.Color.ball_mono
#check Kagome.Color.window_eq
#print Kagome.Color.flag
#check Kagome.Color.flag_bounds
#check Kagome.Color.window_count
#check Kagome.Color.abs_local
#check Kagome.Color.absolute_defect
#check Kagome.Color.unseeded

-- Routing rigidity and the physical counting inequality.

-- Bill
#print Kagome.Cover.box
#check Kagome.Cover.in_box
#print Kagome.Cover.bill
#check Kagome.Cover.global_load
#check Kagome.Cover.sum_deficit
#check Kagome.Cover.star_cap
#check Kagome.Cover.bill_cap
#check Kagome.Cover.bill_near
#check Kagome.Cover.bill_far

-- Closure
#check Kagome.Cover.pair_subset
#check Kagome.Cover.star_pair
#check Kagome.Cover.sealed_star
#print Kagome.Cover.Deep
#check Kagome.Cover.seal_ring
#check Kagome.Cover.next_side
#check Kagome.Cover.next_up
#check Kagome.Cover.next_down

-- Collar
#print Kagome.Cover.shell
#check Kagome.Cover.collar_bounds
#check Kagome.Cover.collision
#check Kagome.Cover.charge

-- Compare
#check Kagome.Cover.crop_mono
#check Kagome.Cover.shell_size
#check Kagome.Cover.compare_loads
#check Kagome.Cover.square_compare
#check Kagome.Cover.physical_active

-- Cost
#check Kagome.Cover.three_sides
#print Kagome.Cover.losses
#print Kagome.Cover.amb
#check Kagome.Cover.anchor_cost
#check Kagome.Cover.bill_sum
#check Kagome.Cover.ambiguity_cost
#check Kagome.Cover.shell_cost

-- Count
#print Kagome.Cover.holes
#check Kagome.Cover.is_hole
#print Kagome.Cover.crop
#check Kagome.Cover.in_crop
#check Kagome.Cover.coverage
#check Kagome.Cover.coverage_hex
#check Kagome.Cover.shell_room
#check Kagome.Cover.shell_cover
#print Kagome.Cover.Covered
#check Kagome.Cover.covered_of_tiles

-- Counting
#print Kagome.Cover.I
#check Kagome.Cover.word_D
#check Kagome.Cover.physical_D
#check Kagome.Cover.one_flip_D
#print Kagome.Cover.gamma
#check Kagome.Cover.gamma_ge
#print Kagome.Cover.Qbound
#print Kagome.Cover.estimates
#check Kagome.Cover.energy_if_Q
#check Kagome.Cover.one_flip_if_Q

-- Directions
#print Kagome.Cover.Dir
#print Kagome.Cover.dir
#print Kagome.Cover.shift
#print Kagome.Cover.spinAt
#print Kagome.Cover.du
#print Kagome.Cover.dv
#check Kagome.Cover.parts
#check Kagome.Cover.shift_lift
#check Kagome.Cover.recover
#check Kagome.Cover.down_eq
#check Kagome.Cover.anchor_dist
#check Kagome.Cover.up_ne
#check Kagome.Cover.down_ne
#check Kagome.Cover.code_bound
#check Kagome.Cover.same_sums
#check Kagome.Cover.no_four
#check Kagome.Cover.six_word

-- Eight
#check Kagome.Cover.separated
#check Kagome.Cover.down_open
#check Kagome.Cover.Strip.up_end
#check Kagome.Cover.Strip.down_end
#check Kagome.Cover.Strip.eight
#check Kagome.Cover.eight_or_ring

-- Embed
#check Kagome.Cover.in_chart
#check Kagome.Cover.on_chart
#print Kagome.Cover.Index
#print Kagome.Cover.Chains
#print Kagome.Cover.Via
#check Kagome.Cover.via_mark
#check Kagome.Cover.via_at
#check Kagome.Cover.start_image
#check Kagome.Cover.unique_image
#check Kagome.Cover.pair_image
#check Kagome.Cover.link_image
#print Kagome.Cover.tracks

-- Hex
#check Kagome.Cover.hex_sides
#check Kagome.Cover.delta
#check Kagome.Cover.four_open
#check Kagome.Cover.six_closed

-- Loads
#print Kagome.Cover.starLoad
#print Kagome.Cover.stripLoad
#print Kagome.Cover.Quota
#print Kagome.Cover.Flow
#print Kagome.Cover.Margin
#check Kagome.Cover.flow_exists
#check Kagome.Cover.Flow.star
#check Kagome.Cover.Flow.nonneg
#check Kagome.Cover.Flow.support
#check Kagome.Cover.star_total
#check Kagome.Cover.Flow.six

-- Margin
#check Kagome.Cover.no_short
#check Kagome.Cover.shift_to_grid
#check Kagome.Cover.face_margin
#check Kagome.Cover.patch_margin
#check Kagome.Cover.square_margin

-- Packing
#print Kagome.Cover.Tiles
#print Kagome.Cover.Full
#print Kagome.Cover.Colored
#check Kagome.Cover.full_color
#check Kagome.Cover.missing_hue
#check Kagome.Cover.agree
#check Kagome.Cover.tests

-- Physical
#print Kagome.Cover.Plan
#print Kagome.Cover.selectPlan
#print Kagome.Cover.board
#print Kagome.Cover.missing
#check Kagome.Cover.missing_eq
#check Kagome.Cover.plan_cover
#check Kagome.Cover.event_binary
#print Kagome.Cover.Compare
#check Kagome.Cover.active_iff
#print Kagome.Cover.cutoff
#print Kagome.Cover.squares
#check Kagome.Cover.square_coverage
#check Kagome.Cover.guide_coverage

-- Result
#print Kagome.Cover.Realized
#check Kagome.Cover.physical_rectangle
#check Kagome.Cover.physical_square
#check Kagome.Cover.torus_cover

-- Rigidity
#check Kagome.Cover.hinge
#check Kagome.Cover.shared
#print Kagome.Cover.Solid
#check Kagome.Cover.step_color
#check Kagome.Cover.propagate
#check Kagome.Cover.rigidity
#check Kagome.Cover.hole_witness

-- Shortfall
#print Kagome.Cover.received
#check Kagome.Cover.Flow.only
#check Kagome.Cover.full_amount
#check Kagome.Cover.partial_amount
#check Kagome.Cover.face_bound
#check Kagome.Cover.hole_exact
#check Kagome.Cover.shortfall

-- Strip
#print Kagome.Cover.Strip
#check Kagome.Cover.strip_exists
#print Kagome.Cover.band
#check Kagome.Cover.Strip.reach

-- Tracks
#print Kagome.Cover.Tracks
#print Kagome.Cover.Ring
#check Kagome.Cover.incident_spin
#check Kagome.Cover.Ring.visits
#check Kagome.Cover.Ring.owner
#check Kagome.Cover.Ring.star
#check Kagome.Cover.Ring.center_unique
#check Kagome.Cover.Ring.distinct
#print Kagome.Cover.tiles


-- Quantum / Reserve
#print Kagome.Quantum.Meets
#print Kagome.Quantum.targets
#print Kagome.Quantum.Root
#check Kagome.Quantum.meets
#check Kagome.Quantum.can_keep
#print Kagome.Quantum.keep
#print Kagome.Quantum.free
#print Kagome.Quantum.nfree
#check Kagome.Quantum.keep_spec
#check Kagome.Quantum.sufficient
#check Kagome.Quantum.supply_volume
#print Kagome.Quantum.order
#print Kagome.Quantum.anchor
#check Kagome.Quantum.anchor_inj
#check Kagome.Quantum.anchor_mem
#check Kagome.Quantum.exists_old
#print Kagome.Quantum.old
#check Kagome.Quantum.old_spec
#check Kagome.Quantum.old_type
#check Kagome.Quantum.only_old

-- Quantum / Modes
#print Kagome.Quantum.side
#check Kagome.Quantum.side_zero
#check Kagome.Quantum.side_inj
#check Kagome.Quantum.side_up
#print Kagome.Quantum.row
#check Kagome.Quantum.row_pos
#check Kagome.Quantum.row_formula
#check Kagome.Quantum.rows_le

-- Quantum / Embed
#print Kagome.Quantum.setSide
#check Kagome.Quantum.up_side
#check Kagome.Quantum.free_iff
#print Kagome.Quantum.fixed
#print Kagome.Quantum.embed
#check Kagome.Quantum.at_free
#check Kagome.Quantum.at_fixed
#check Kagome.Quantum.base_word
#check Kagome.Quantum.embed_inj
#check Kagome.Quantum.unchanged
#check Kagome.Quantum.exterior
#check Kagome.Quantum.reserve_fixed
#check Kagome.Quantum.remains
#check Kagome.Quantum.size_embed
#check Kagome.Quantum.count_same

-- Quantum / Disjoint
#check Kagome.Quantum.same_occupied
#check Kagome.Quantum.identify
#print Kagome.Quantum.Bundle
#print Kagome.Quantum.realize
#check Kagome.Quantum.unique_word
#print Kagome.Quantum.rest
#check Kagome.Quantum.occupied_zero
#check Kagome.Quantum.rest_clear
#check Kagome.Quantum.restore
#check Kagome.Quantum.swap_other
#check Kagome.Quantum.swap_word

-- Quantum / Exterior
#check Kagome.Quantum.physical_charge
#print Kagome.Quantum.Entry
#print Kagome.Quantum.entries
#print Kagome.Quantum.label
#check Kagome.Quantum.entry_inj
#check Kagome.Quantum.rest_local
#check Kagome.Quantum.rest_outside

-- Quantum / Rank
#print Kagome.Quantum.past
#check Kagome.Quantum.past_iff
#print Kagome.Quantum.decay
#print Kagome.Quantum.ticket
#check Kagome.Quantum.decay_nonneg
#check Kagome.Quantum.ticket_nonneg
#check Kagome.Quantum.decay_le_one
#check Kagome.Quantum.ticket_step
#check Kagome.Quantum.ticket_sum

-- Quantum / Annuli
#print Kagome.Quantum.scale
#check Kagome.Quantum.scale_min
#check Kagome.Quantum.scale_gap
#print Kagome.Quantum.Alert
#print Kagome.Quantum.Band
#check Kagome.Quantum.separate
#check Kagome.Quantum.current_alert
#check Kagome.Quantum.earlier_change

-- Quantum / Budget
#check Kagome.Quantum.rank_le
#check Kagome.Quantum.regular_paid
#check Kagome.Quantum.extra_paid

-- Quantum / Volume
#print Kagome.Quantum.offsets
#check Kagome.Quantum.four_offsets
#check Kagome.Quantum.near_offset
#check Kagome.Quantum.sixteen
#print Kagome.Quantum.vol
#check Kagome.Quantum.vol_pos
#check Kagome.Quantum.vol_ratio
#check Kagome.Quantum.center_factor
#check Kagome.Quantum.fee_le

-- Quantum / Mass
#print Kagome.Quantum.prob
#print Kagome.Quantum.failedMass
#check Kagome.Quantum.leakage
#print Kagome.Quantum.fee
#check Kagome.Quantum.sum_fee
#check Kagome.Quantum.group_sum
#check Kagome.Quantum.fees_le
#check Kagome.Quantum.center_estimate

-- Quantum / Incidence
#print Kagome.Quantum.both
#check Kagome.Quantum.both_nonneg
#check Kagome.Quantum.incidence
#check Kagome.Quantum.failed_sum
#check Kagome.Quantum.local_count
#check Kagome.Quantum.total_failure
#check Kagome.Quantum.centers
#print Kagome.Quantum.pairMass
#print Kagome.Quantum.loss
#check Kagome.Quantum.pair_estimate

-- Quantum / Loss
#check Kagome.Quantum.ordinary_loss
#check Kagome.Quantum.extra_loss
#check Kagome.Quantum.geometric
#check Kagome.Quantum.all_loss

-- Quantum / Account
#print Kagome.Quantum.spend
#check Kagome.Quantum.regular_sum
#check Kagome.Quantum.regular_mass
#check Kagome.Quantum.extra_mass
#print Kagome.Quantum.allMass
#check Kagome.Quantum.pair_total
#check Kagome.Quantum.all_pairs

-- Quantum / Switches
#print Kagome.Quantum.ScaleCover
#check Kagome.Quantum.cutoff
#print Kagome.Quantum.pairHits
#check Kagome.Quantum.hits_pos
#check Kagome.Quantum.hit_ambiguous
#check Kagome.Quantum.hits_cover

-- Quantum / Ambiguity
#check Kagome.Quantum.distribute
#check Kagome.Quantum.two_events
#check Kagome.Quantum.average_hits
#check Kagome.Quantum.average_cover
#check Kagome.Quantum.sharp_Q
#check Kagome.Quantum.physical_Q

-- Quantum / Bulk
#print Kagome.Quantum.physical_estimates
#check Kagome.Quantum.bulk
#check Kagome.Quantum.one_flip
#check Kagome.Quantum.shifted_scalar
#check Kagome.Quantum.physical_energy
#check Kagome.Quantum.extra_energy
#check Kagome.Quantum.uniform_bulk
#check Kagome.Quantum.lattice_Q
#check Kagome.Quantum.lattice_energy

-- Plateau / Slices
#print Kagome.Plateau.piece
#print Kagome.Plateau.levels
#check Kagome.Plateau.contains
#check Kagome.Plateau.support
#check Kagome.Plateau.here
#check Kagome.Plateau.sum_piece
#check Kagome.Plateau.by_level
#check Kagome.Plateau.all_zero
#check Kagome.Plateau.agree_piece

-- Plateau / Forms
#print Kagome.Plateau.Vec
#print Kagome.Plateau.Operator
#print Kagome.Plateau.size
#print Kagome.Plateau.form
#print Kagome.Plateau.Pure
#print Kagome.Plateau.Preserves
#check Kagome.Plateau.pure_piece
#check Kagome.Plateau.size_pos
#check Kagome.Plateau.size_split
#check Kagome.Plateau.output_at
#check Kagome.Plateau.form_split
#check Kagome.Plateau.size_scale
#check Kagome.Plateau.form_scale
#print Kagome.Plateau.unitFactor
#check Kagome.Plateau.factor_size
#check Kagome.Plateau.normalized
#check Kagome.Plateau.pure_scale
#check Kagome.Plateau.form_eigen

-- Plateau / Minimum
#print Kagome.Plateau.Ground
#print Kagome.Plateau.SectorBounds
#check Kagome.Plateau.unnormalized
#check Kagome.Plateau.full_space
#check Kagome.Plateau.ground_iff
#check Kagome.Plateau.form_add
#check Kagome.Plateau.form_sub
#check Kagome.Plateau.form_smul
#check Kagome.Plateau.form_offset

-- Plateau / Product
#print Kagome.Plateau.Admissible
#print Kagome.Plateau.productState
#check Kagome.Plateau.product_pure
#check Kagome.Plateau.product_ne
#check Kagome.Plateau.off_color
#check Kagome.Plateau.collision
#print Kagome.Plateau.eraseRow
#check Kagome.Plateau.off_row
#check Kagome.Plateau.opposite_rows

-- Plateau / Cycle
#print Kagome.Plateau.TripleOK
#check Kagome.Plateau.rotate
#check Kagome.Plateau.local_pair
#print Kagome.Plateau.trap
#print Kagome.Plateau.signAt
#print Kagome.Plateau.OneCorner
#check Kagome.Plateau.sign_ne
#check Kagome.Plateau.triangle_cancels
#check Kagome.Plateau.witness

-- Plateau / Honeycomb
#print Kagome.Plateau.Spins
#print Kagome.Plateau.Cells
#print Kagome.Plateau.Color3
#print Kagome.Plateau.source
#print Kagome.Plateau.target
#print Kagome.Plateau.first
#print Kagome.Plateau.second
#print Kagome.Plateau.third
#check Kagome.Plateau.cycle_eq
#check Kagome.Plateau.all_different
#check Kagome.Plateau.increment
#check Kagome.Plateau.rainbow
#check Kagome.Plateau.corner
#print Kagome.Plateau.cellsOf
#print Kagome.Plateau.crystal
#check Kagome.Plateau.crystal_ne
#check Kagome.Plateau.crystal_cancel
#check Kagome.Plateau.equal_cells
#check Kagome.Plateau.cell_count
#check Kagome.Plateau.spin_count
#check Kagome.Plateau.crystal_sector

-- Plateau / Sites
#print Kagome.Plateau.raise
#print Kagome.Plateau.lower
#print Kagome.Plateau.num
#print Kagome.Plateau.spinZ
#check Kagome.Plateau.raise_apply
#check Kagome.Plateau.lower_apply
#check Kagome.Plateau.num_apply
#check Kagome.Plateau.z_apply
#print Kagome.Plateau.bond
#check Kagome.Plateau.hopping
#check Kagome.Plateau.z_preserves
#check Kagome.Plateau.add_pres
#check Kagome.Plateau.sub_pres
#check Kagome.Plateau.scale_pres
#check Kagome.Plateau.sum_pres
#check Kagome.Plateau.bond_preserves

-- Plateau / Triangle
#print Kagome.Plateau.raise3
#print Kagome.Plateau.lower3
#print Kagome.Plateau.bonds3
#print Kagome.Plateau.sumZ
#print Kagome.Plateau.penalty
#check Kagome.Plateau.bond_expansion
#check Kagome.Plateau.triangle_shift
#check Kagome.Plateau.pair_zero
#check Kagome.Plateau.triple_zero

-- Plateau / Positive
#check Kagome.Plateau.adjoint
#check Kagome.Plateau.gram3
#check Kagome.Plateau.pair_nonneg
#check Kagome.Plateau.penalty_nonneg
#check Kagome.Plateau.form_sum

-- Plateau / Magnet
#print Kagome.Plateau.moment
#print Kagome.Plateau.spinValue
#check Kagome.Plateau.moment_preserves
#check Kagome.Plateau.moment_apply
#check Kagome.Plateau.moment_eigen
#check Kagome.Plateau.moment_form
#print Kagome.Plateau.fraction
#check Kagome.Plateau.ratio
#check Kagome.Plateau.measured

-- Plateau / Hamiltonian
#print Kagome.Plateau.exchangeSum
#print Kagome.Plateau.H
#print Kagome.Plateau.K
#print Kagome.Plateau.polarized
#check Kagome.Plateau.H_preserves
#check Kagome.Plateau.count_both
#check Kagome.Plateau.exchange_expansion
#check Kagome.Plateau.field_shift
#check Kagome.Plateau.saturation
#check Kagome.Plateau.K_nonneg
#check Kagome.Plateau.shift_form

-- Plateau / Crystal
#print Kagome.Plateau.filling
#print Kagome.Plateau.periodicState
#print Kagome.Plateau.reference
#print Kagome.Plateau.density
#check Kagome.Plateau.crystal_unit
#check Kagome.Plateau.crystal_pure
#check Kagome.Plateau.crystal_kernel
#check Kagome.Plateau.eval_at
#check Kagome.Plateau.crystal_eigen
#check Kagome.Plateau.crystal_value
#check Kagome.Plateau.spins_eq
#check Kagome.Plateau.density_formula

-- Plateau / Pinning
#print Kagome.Plateau.Floor
#check Kagome.Plateau.cost
#check Kagome.Plateau.pin
#check Kagome.Plateau.lower_all
#check Kagome.Plateau.exact_minimum
#check Kagome.Plateau.crystal_ground
#check Kagome.Plateau.plateau

-- Plateau / Eigenspace
#check Kagome.Plateau.no_pair
#check Kagome.Plateau.detect
#check Kagome.Plateau.ker_of_zero
#check Kagome.Plateau.ground_kernel
#check Kagome.Plateau.ground_eigen

-- Plateau / EdgeBound
#check Kagome.Plateau.diagonal_limit
#check Kagome.Plateau.z_contract
#check Kagome.Plateau.z_limit
#check Kagome.Plateau.raise_limit
#check Kagome.Plateau.pair_limit
#check Kagome.Plateau.cross_limit
#check Kagome.Plateau.hop_limit
#check Kagome.Plateau.bond_limit

-- Plateau / Open
#print Kagome.Plateau.absent
#print Kagome.Plateau.keepZ
#print Kagome.Plateau.keepBond
#print Kagome.Plateau.keep3
#print Kagome.Plateau.openMoment
#check Kagome.Plateau.zero_form
#check Kagome.Plateau.missingZ
#check Kagome.Plateau.missingBond
#check Kagome.Plateau.missing3
#check Kagome.Plateau.absent_sum
#check Kagome.Plateau.moment_error
#print Kagome.Plateau.openExchange
#print Kagome.Plateau.openH
#check Kagome.Plateau.incidence_twice
#check Kagome.Plateau.exchange_error
#print Kagome.Plateau.toll
#check Kagome.Plateau.surface

-- Plateau / Squeeze
#print Kagome.Plateau.missing
#check Kagome.Plateau.missing_nonneg
#check Kagome.Plateau.field_line
#check Kagome.Plateau.density_line
#check Kagome.Plateau.open_line
#check Kagome.Plateau.trial
#check Kagome.Plateau.open_lower
#check Kagome.Plateau.energy_surface
#check Kagome.Plateau.magnetic_surface

-- Plateau / Boxes
#print Kagome.Plateau.Spans
#print Kagome.Plateau.Long
#print Kagome.Plateau.Uniform
#print Kagome.Plateau.pad
#check Kagome.Plateau.larger
#check Kagome.Plateau.padding
#print Kagome.Plateau.Rect
#print Kagome.Plateau.right
#print Kagome.Plateau.above
#check Kagome.Plateau.generated_box
#check Kagome.Plateau.periods_box
#print Kagome.Plateau.boxPaint
#check Kagome.Plateau.box_colors
#print Kagome.Plateau.indices
#print Kagome.Plateau.rectangle
#print Kagome.Plateau.sample
#check Kagome.Plateau.index_card
#check Kagome.Plateau.sample_card
#check Kagome.Plateau.site_total

-- Plateau / Boundary
#print Kagome.Plateau.pad_ne
#print Kagome.Plateau.Host
#print Kagome.Plateau.active
#print Kagome.Plateau.openBox
#check Kagome.Plateau.active_count
#check Kagome.Plateau.active_pos
#check Kagome.Plateau.surface_area
#check Kagome.Plateau.per_spin

-- Plateau / Existence
#check Kagome.Plateau.continuous_size
#check Kagome.Plateau.continuous_form
#check Kagome.Plateau.ground_exists

-- Plateau / Limit
#print Kagome.Plateau.Thermodynamic
#check Kagome.Plateau.threshold
#check Kagome.Plateau.interior
#check Kagome.Plateau.open_limit

-- Plateau / Operators
#check Kagome.Plateau.same_num
#check Kagome.Plateau.same_z
#check Kagome.Plateau.same_bond
#check Kagome.Plateau.same_triangle
#check Kagome.Plateau.same_moment
#check Kagome.Plateau.same_K
#check Kagome.Plateau.same_exchange
#check Kagome.Plateau.same_H
#check Kagome.Plateau.same_weight

-- Plateau / Result
#print Kagome.Plateau.width
#check Kagome.Plateau.width_pos
#check Kagome.Plateau.from_guide
#print Kagome.Plateau.Periodic
#check Kagome.Plateau.periodic_plateau
#check Kagome.Plateau.open_plateau
#check Kagome.Plateau.seven_ninths
#check Kagome.Plateau.three_states
#check Kagome.Plateau.all_minimizers

-- Plateau / Independent
#print Kagome.Plateau.selectEdge
#check Kagome.Plateau.select_inj
#check Kagome.Plateau.exclusive
#check Kagome.Plateau.independent

-- Plateau / Seam
#check Kagome.Plateau.index_iff
#check Kagome.Plateau.no_wrap
#check Kagome.Plateau.down_base
#check Kagome.Plateau.seam

-- The Pauli operator interface
#check Kagome.Pauli.sub
#check Kagome.Pauli.scaled
#check Kagome.Pauli.zero
#check Kagome.Pauli.z
#check Kagome.Pauli.hop
#check Kagome.Pauli.pair
#check Kagome.Pauli.periodic_selfadjoint
#check Kagome.Pauli.induced_selfadjoint
#print Kagome.Pauli.totalZ
#print Kagome.Pauli.heisenberg
#check Kagome.Pauli.dictionary
#check Kagome.Pauli.spin_half_plateau

-- Variational extension on the fixed 29-site patch
#print Kagome.Variational.Frozen
#check Kagome.Variational.Frozen.raise_zero
#check Kagome.Variational.Frozen.z_up
#print Kagome.Variational.transverse
#print Kagome.Variational.bond
#print Kagome.Variational.interaction
#check Kagome.Variational.bond_one
#check Kagome.Variational.bond_expand
#check Kagome.Variational.transverse_element
#check Kagome.Variational.Frozen.transverse_zero
#check Kagome.Variational.Frozen.longitudinal
#check Kagome.Variational.Frozen.bond_element
#check Kagome.Variational.Frozen.field
#check Kagome.Variational.interaction_element
#print Kagome.Variational.On
#check Kagome.Variational.On.frozen
#check Kagome.Variational.On.raise
#check Kagome.Variational.On.number
#print Kagome.Variational.join
#check Kagome.Variational.join_on
#check Kagome.Variational.join_sector
#check Kagome.Variational.join_comm
#check Kagome.Variational.join_raise
#check Kagome.Variational.join_number
#check Kagome.Variational.bra_on
#check Kagome.Variational.bra_join
#check Kagome.Variational.mass_join
#check Kagome.Variational.Frozen.number_zero
#check Kagome.Variational.off_raise
#check Kagome.Variational.off_number
#check Kagome.Variational.Frozen.interaction_zero
#check Kagome.Variational.off_interaction
#check Kagome.Variational.interaction_join
#check Kagome.Variational.number_join
#print Kagome.Variational.tri
#print Kagome.Variational.periodicSum
#print Kagome.Variational.xxz
#print Kagome.Variational.relative
#print Kagome.Variational.polarized
#print Kagome.Variational.cost
#check Kagome.Variational.xxz_one
#check Kagome.Variational.tri_expand
#check Kagome.Variational.periodic_expand
#check Kagome.Variational.xxz_expand
#check Kagome.Variational.xxz_form
#check Kagome.Variational.cost_shift
#print Kagome.Variational.Factors
#check Kagome.Variational.from_element
#check Kagome.Variational.Factors.add
#check Kagome.Variational.Factors.scale
#check Kagome.Variational.Factors.sum
#print Kagome.Variational.Apart
#check Kagome.Variational.Apart.disjoint
#check Kagome.Variational.Apart.pair
#check Kagome.Variational.relative_factors
#check Kagome.Variational.cost_join
#check Kagome.Variational.energy_join
#check Kagome.Variational.vacuum_on
#check Kagome.Variational.vacuum_sector
#check Kagome.Variational.Apart.union
#check Kagome.Variational.vacuum_cost
#check Kagome.Variational.assemble
#check Kagome.Variational.bond_swap
#print Kagome.Variational.touching
#print Kagome.Variational.diag
#print Kagome.Variational.east
#print Kagome.Variational.north
#check Kagome.Variational.diag_faces
#check Kagome.Variational.four_distinct
#check Kagome.Variational.star_bonds
#check Kagome.Variational.frozen_star
#print Kagome.Variational.Corner
#check Kagome.Variational.corner_unique
#print Kagome.Variational.Guards
#print Kagome.Variational.Covers
#check Kagome.Variational.by_faces
#check Kagome.Variational.separate
#print Kagome.Variational.ringSites
#print Kagome.Variational.stepA
#print Kagome.Variational.stepB
#print Kagome.Variational.centers
#print Kagome.Variational.bridges
#print Kagome.Variational.block
#check Kagome.Variational.ring_covers
#check Kagome.Variational.bridge_covers
#check Kagome.Variational.block_covers
#check Kagome.Variational.centers_color
#check Kagome.Variational.blocks_apart
#print Kagome.Variational.Sq
#print Kagome.Variational.ex
#print Kagome.Variational.ey
#print Kagome.Variational.hue
#check Kagome.Variational.hue_ex
#check Kagome.Variational.hue_ey
#print Kagome.Variational.left12
#print Kagome.Variational.right12
#print Kagome.Variational.mid12
#check Kagome.Variational.layout12
#check Kagome.Variational.apart12
#check Kagome.Variational.shared12
#check Kagome.Variational.missing_bond12
#print Kagome.Variational.pairs
#print Kagome.Variational.up3
#print Kagome.Variational.dn3
#print Kagome.Variational.localXXZ
#check Kagome.Variational.interaction_hop
#check Kagome.Variational.local_expand
#check Kagome.Variational.local_zero
#check Kagome.Variational.saturation
#check Kagome.Variational.cost_zero
#check Kagome.Variational.costs_of_sector
#print Kagome.Variational.high
#print Kagome.Variational.low
#check Kagome.Variational.split_row
#check Kagome.Variational.split_gram
#check Kagome.Variational.triangle_pos
#check Kagome.Variational.saturation_pos
#print Kagome.Variational.rings
#check Kagome.Variational.rings_covers
#check Kagome.Variational.endpoints
#print Kagome.Variational.background
#check Kagome.Variational.background_on
#check Kagome.Variational.background_cancel
#print Kagome.Variational.Attains
#check Kagome.Variational.normalize
#check Kagome.Variational.remaining_rings
#check Kagome.Variational.Attains.plus
#check Kagome.Variational.many_blocks
#check Kagome.Variational.blocks_cover
#check Kagome.Variational.packed
#check Kagome.Variational.four_centers
#print Kagome.Variational.parity
#print Kagome.Variational.offsets
#check Kagome.Variational.all_parities
#check Kagome.Variational.translate
#print Kagome.Variational.anchors
#check Kagome.Variational.anchor_color
#check Kagome.Variational.packing_disjoint
#check Kagome.Variational.tile
#check Kagome.Variational.tile_count
#print Kagome.Variational.bottom
#check Kagome.Variational.bottom_minimum
#check Kagome.Variational.bottom_le
#print Kagome.Variational.line
#check Kagome.Variational.trial_energy
#check Kagome.Variational.variational
#check Kagome.Variational.at_zero
#print Kagome.Variational.side
#print Kagome.Variational.side_nonzero
#check Kagome.Variational.side_big
#check Kagome.Variational.side_three
#print Kagome.Variational.volume
#print Kagome.Variational.difference
#print Kagome.Variational.finiteWidth
#print Kagome.Variational.agreement
#print Kagome.Variational.bulkWidth
#check Kagome.Variational.spin_volume
#check Kagome.Variational.finite_bound
#check Kagome.Variational.even_bound
#check Kagome.Variational.zero_agrees
#check Kagome.Variational.bulk_bound
#print Kagome.Variational.lift
#check Kagome.Variational.lift_on
#check Kagome.Variational.lift_at
#check Kagome.Variational.lift_sector
#print Kagome.Variational.Faithful
#check Kagome.Variational.faithful_mem
#check Kagome.Variational.lift_raise
#check Kagome.Variational.lift_number
#print Kagome.Variational.localBra
#print Kagome.Variational.weightD
#check Kagome.Variational.local_bra
#check Kagome.Variational.lift_mass
#print Kagome.Variational.localBond
#check Kagome.Variational.lift_bond
#print Kagome.Variational.Plane
#print Kagome.Variational.eastStep
#print Kagome.Variational.northStep
#print Kagome.Variational.patch29
#print Kagome.Variational.faces29
#print Kagome.Variational.halo
#print Kagome.Variational.localBonds
#print Kagome.Variational.bonds29
#print Kagome.Variational.inside29
#print Kagome.Variational.outward29
#check Kagome.Variational.mem_faces
#check Kagome.Variational.patch_in_halo
#print Kagome.Variational.InBox
#check Kagome.Variational.chart_box
#check Kagome.Variational.chart_counts
#print Kagome.Variational.reducePoint
#print Kagome.Variational.point
#print Kagome.Variational.siteMap
#print Kagome.Variational.faceMap
#check Kagome.Variational.reduce_e
#check Kagome.Variational.reduce_n
#check Kagome.Variational.short_coord
#check Kagome.Variational.point_inj
#check Kagome.Variational.site_inj
#check Kagome.Variational.patch_inj
#check Kagome.Variational.face_inj
#check Kagome.Variational.chart_image
#check Kagome.Variational.block_card
#check Kagome.Variational.map_triangle
#check Kagome.Variational.map_incident
#check Kagome.Variational.hits_chart
#print Kagome.Variational.PatchState
#print Kagome.Variational.faceValue
#print Kagome.Variational.patchValue
#check Kagome.Variational.chart_term
#check Kagome.Variational.outside_term
#check Kagome.Variational.exchange_chart
#check Kagome.Variational.one_block
#check Kagome.Variational.local_affine
#check Kagome.Variational.patch_affine
#print Kagome.Variational.Word
#print Kagome.Variational.Coeff
#print Kagome.Variational.coeff5
#print Kagome.Variational.vector5
#print Kagome.Variational.removed
#print Kagome.Variational.occupied
#print Kagome.Variational.intD
#print Kagome.Variational.swapSum
#print Kagome.Variational.pairSum
#print Kagome.Variational.intFace
#print Kagome.Variational.intT
#print Kagome.Variational.intP
#check Kagome.Variational.vector_on
#check Kagome.Variational.vector_sector
#check Kagome.Variational.int_bra
#check Kagome.Variational.int_mass
#check Kagome.Variational.int_hop
#check Kagome.Variational.int_pair
#check Kagome.Variational.int_bond
#check Kagome.Variational.int_energy
#print Kagome.Variational.Certificate
#print Kagome.Variational.quotient
#check Kagome.Variational.certificate_block
#check Kagome.Variational.both_widths
#check Kagome.Variational.heisenberg_if
#check Kagome.Variational.xxz_if

-- 29-site integer certificate and indexing
#print Kagome.Local29.positions
#print Kagome.Local29.mode
#print Kagome.Local29.Layout
#check Kagome.Local29.contraction
#check Kagome.Local29.Layout.norm
#check Kagome.Local29.Layout.hop
#check Kagome.Local29.Layout.pair
#check Kagome.Local29.outward
#check Kagome.Local29.geometry
#check Kagome.Local29.Batch.physical
#check Kagome.Local29.witness
#check Kagome.Local29.table_length
#print Kagome.Local29.Valid
#print Kagome.Local29.adjacent
#check Kagome.Local29.encodes
#check Kagome.Local29.covered
#check Kagome.Local29.outside_table
#check Kagome.Local29.rank_bijective
#check Kagome.Local29.numbering
#check Kagome.Local29.lexicographic
#check Kagome.Local29.lookup
#print Kagome.Local29.amplitudes
#check Kagome.Local29.sums
#check Kagome.Local29.certified
#check Kagome.Local29.xxz_upper
#check Kagome.Local29.xxz_closed

-- All five-subsets, exact lifting and both 29-site upper bounds
#print Kagome.Isotropic.radix
#print Kagome.Isotropic.encode
#print Kagome.Isotropic.scan
#print Kagome.Isotropic.Chunk
#check Kagome.Isotropic.stateTree
#check Kagome.Isotropic.chunk
#check Kagome.Isotropic.bounded
#check Kagome.Isotropic.membership
#print Kagome.Isotropic.SectorWord
#check Kagome.Isotropic.sector_card
#check Kagome.Isotropic.rank_bijective
#check Kagome.Isotropic.numbering
#check Kagome.Isotropic.lexicographic
#check Kagome.Isotropic.lookup
#check Kagome.Isotropic.table_length
#check Kagome.Isotropic.residue
#check Kagome.Isotropic.magnitude
#check Kagome.Isotropic.lift_residue
#check Kagome.Isotropic.signed
#print Kagome.Isotropic.amplitudes
#check Kagome.Isotropic.norm
#check Kagome.Isotropic.bonds
#check Kagome.Isotropic.sums
#check Kagome.Isotropic.certified
#check Kagome.Isotropic.heisenberg_upper
#check Kagome.Isotropic.below_210
#check Kagome.Isotropic.two_witnesses
#check Kagome.Isotropic.easy_plane
#check Kagome.Isotropic.finite_gain
#check Kagome.Isotropic.density_gain
