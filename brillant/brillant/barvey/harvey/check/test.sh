#!/bin/sh

if (diff certify.run certify.log); then
  echo "Your installation of haRVey is certified"
else
  echo "Your installation of haRVey has failed"
fi

