# What can the printer count on?

Read the [contract](CONTRACT.md) first. Have a printer, editor and wallet
author each write down the smallest history they think would distinguish
the cases below. For every answer, name who could verify it and what they
would have to retain. Keep disagreements even if all tests pass.

The test app sells repeatable tickets. Each copy costs the buyer two
units, one to the artist and one to the current editor. Six units start
with the buyer. Everyone else starts with zero. Each row starts over.

| Question | Prediction before running the kernel |
| --- | --- |
| Can the printer rely on a successful preview? | Sell one ticket. Both [printing](desk.py) and [music](delta.py) can preview spending the editor's only unit. Commit music first. Even a freshly signed print finish fails. The original quote survives, so selling one more ticket lets the printer collect. |
| What if a four-copy sale fails on the editor's share? | The artist could receive four alone. Neither receives anything. The original head still accepts a presigned three-copy sale with exactly one delivery instruction. |
| Which of two designs wins when each is submitted twice? | Four independent handles contend for the same head. Both winners' replies agree, both other requests fail and only one copy sells. The winning design is unspecified. |
| Does changing editor invalidate a lost receipt? | Retrying a committed order after succession returns the original receipt. A pending authorization from the old era fails. Buying again under the new editor produces identical delivery instructions at another revision. Deduplicating solely by effect bytes would lose a sale. |
| Can we buy the same music twice? | A ticket sale intervenes. Exact retry retrieves issue one. A new signature for issue one fails despite available funds. Issue two succeeds. The musician can still land issue one's parcel. |
| Can a signed action travel between divergent copies? | Two copies independently sell different designs with equal counters and balances. Each accepts its own sale. A subsequent authorization names one history and must fail on the other. This does not select the canonical copy. |

Run `python3 -B -m unittest -v community_press.test_predictions` on a
private build host. [The tests](test_predictions.py) discard one returned
receipt and reopen the store. They do not interrupt a filesystem write or
dispatch external effects. Prioritize a durable printer reservation if
the product promises fulfillment at quote time.
