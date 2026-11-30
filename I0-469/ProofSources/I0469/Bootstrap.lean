module
public import I0469.Bootstrap.Segment1
public import I0469.Bootstrap.Segment2
public import I0469.Bootstrap.Segment3
public import I0469.Bootstrap.Segment4
public import I0469.Bootstrap.Segment5
public import I0469.Bootstrap.Segment6
public import I0469.Bootstrap.Segment7
public import I0469.Bootstrap.Segment8
public import I0469.Bootstrap.Segment9

@[expose] public section
namespace PalomarI0469

theorem packed_loader_exact : packedRun machine 39753 start = some loaderExit := by
  have trace := startupSegment1
  exact trace

theorem packed_calibration_exact : packedRun machine 1005660 start = some calibrationExit := by
  have trace := (join (join (join startupSegment1 startupSegment2) (join startupSegment3 startupSegment4)) (join (join startupSegment5 startupSegment6) (join startupSegment7 (join startupSegment8 startupSegment9))))
  exact trace

end PalomarI0469
