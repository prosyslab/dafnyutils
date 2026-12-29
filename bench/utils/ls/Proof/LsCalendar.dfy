include "../Spec/LsTime.dfy"

// Computes the calendar date that LsTime.Calendar describes.
module LsCalendar {
  import Decimal
  import M = LsTime

  lemma YearStep(year: int)
    ensures M.MarchYearStart(year + 1) - M.MarchYearStart(year) ==
            (if M.Leap(year + 1) then 366 else 365)
  {
    reveal M.MarchYearStart();
    assert (year + 1) / 4 - year / 4 == (if (year + 1) % 4 == 0 then 1 else 0);
    assert (year + 1) / 100 - year / 100 == (if (year + 1) % 100 == 0 then 1 else 0);
    assert (year + 1) / 400 - year / 400 == (if (year + 1) % 400 == 0 then 1 else 0);
    assert (year + 1) % 400 == 0 ==> (year + 1) % 100 == 0;
    assert (year + 1) % 100 == 0 ==> (year + 1) % 4 == 0;
  }

  lemma EraValue(era: int)
    ensures M.MarchYearStart(400 * era) == 146097 * era
  {
    reveal M.MarchYearStart();
    assert (400 * era) / 4 == 100 * era;
    assert (400 * era) / 100 == 4 * era;
    assert (400 * era) / 400 == era;
  }

  lemma EraStart(era: int)
    ensures M.MarchYearStart(400 * era) == 146097 * era
    ensures M.MarchYearStart(400 * era + 400) == 146097 * (era + 1)
  {
    EraValue(era);
    EraValue(era + 1);
  }

  lemma MonthStep(year: int, month: int)
    requires 0 <= month < 12
    ensures (if month < 11 then M.MarchMonthStart(month + 1)
             else if M.Leap(year + 1) then 366 else 365) - M.MarchMonthStart(month) ==
            M.MonthLength(if month < 10 then year else year + 1,
                          if month < 10 then month + 3 else month - 9)
  {
    if month == 0 {} else if month == 1 {} else if month == 2 {}
    else if month == 3 {} else if month == 4 {} else if month == 5 {}
    else if month == 6 {} else if month == 7 {} else if month == 8 {}
    else if month == 9 {} else if month == 10 {} else {}
  }

  method FindYear(absoluteDay: int) returns (year: int, firstDay: int)
    ensures firstDay == M.MarchYearStart(year)
    ensures firstDay <= absoluteDay < firstDay + (if M.Leap(year + 1) then 366 else 365)
  {
    var era := absoluteDay / 146097;
    EraStart(era);
    year := era * 400;
    firstDay := M.MarchYearStart(year);
    YearStep(year);
    while firstDay + (if M.Leap(year + 1) then 366 else 365) <= absoluteDay
      invariant era * 400 <= year < era * 400 + 400
      invariant firstDay == M.MarchYearStart(year)
      invariant firstDay <= absoluteDay < M.MarchYearStart(era * 400 + 400)
      decreases era * 400 + 400 - year
    {
      YearStep(year);
      if year + 1 == era * 400 + 400 {
        assert false;
      }
      year := year + 1;
      firstDay := M.MarchYearStart(year);
    }
  }

  method FindMonth(year: int, dayOfYear: int) returns (month: int)
    requires 0 <= dayOfYear < (if M.Leap(year + 1) then 366 else 365)
    ensures 0 <= month < 12
    ensures 1 <= dayOfYear - M.MarchMonthStart(month) + 1 <=
            M.MonthLength(if month < 10 then year else year + 1,
                          if month < 10 then month + 3 else month - 9)
  {
    month := 0;
    while month < 11 && M.MarchMonthStart(month + 1) <= dayOfYear
      invariant 0 <= month <= 11
      invariant M.MarchMonthStart(month) <= dayOfYear
      invariant dayOfYear < (if M.Leap(year + 1) then 366 else 365)
      decreases 11 - month
    {
      month := month + 1;
    }
    MonthStep(year, month);
  }

  method {:isolate_assertions} Convert(seconds: int) returns (civil: M.Civil)
    ensures M.Calendar(seconds, civil)
  {
    var absoluteDay := seconds / 86400 + 719468;
    var year, firstDay := FindYear(absoluteDay);
    var dayOfYear := absoluteDay - firstDay;
    var month := FindMonth(year, dayOfYear);
    assert 0 <= seconds % 86400 < 86400;
    civil := M.Civil(if month < 10 then year else year + 1,
                     if month < 10 then month + 3 else month - 9,
                     dayOfYear - M.MarchMonthStart(month) + 1,
                     seconds % 86400 / 3600,
                     seconds % 86400 % 3600 / 60,
                     seconds % 86400 % 3600 % 60);
  }

  method TimeText(form: M.TimeForm, seconds: int, nanoseconds: int, now: int) returns (text: string)
    ensures M.TimeShown(form, seconds, nanoseconds, now, text)
  {
    if form.EpochForm? {
      text := Decimal.IntText(seconds);
    } else {
      var civil := Convert(seconds);
      if M.Representable(civil.year) {
        text := M.CivilText(form, civil, nanoseconds, M.Recent(seconds, nanoseconds, now));
      } else {
        text := M.Right(Decimal.IntText(seconds), M.ExpectedWidth(form));
      }
    }
  }
}
